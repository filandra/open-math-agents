import OMAStatements.S_mo_378422

open ZeroAtInftyContinuousMap Filter
open scoped Topology

noncomputable section

abbrev X : Type := Unit ⊕ ℝ

def x₀ : X := Sum.inl ()

-- characteristic function of {x₀}
def χ : C(X, ℂ) := ⟨fun x => if x = x₀ then 1 else 0, by
  rw [continuous_sum_dom]
  constructor
  · have h : (fun x => if x = x₀ then (1:ℂ) else 0) ∘ Sum.inl = fun _ => 1 := by
      funext u; simp [x₀]
    rw [h]; exact continuous_const
  · have h : (fun x => if x = x₀ then (1:ℂ) else 0) ∘ Sum.inr = fun _ => 0 := by
      funext t; simp [x₀]
    rw [h]; exact continuous_const⟩

lemma χ_tendsto : Tendsto (χ : X → ℂ) (cocompact X) (𝓝 0) := by
  intro U hU
  obtain ⟨V, hVU, -, hV0⟩ := mem_nhds_iff.mp hU
  rw [mem_map, Filter.mem_cocompact]
  refine ⟨{x₀}, isCompact_singleton, ?_⟩
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_preimage] at hx ⊢
  have hχx : χ x = 0 := by
    have h : χ x = if x = x₀ then (1:ℂ) else 0 := rfl
    rw [h, if_neg hx]
  rw [hχx]
  exact hVU hV0

def p₀ : ZeroAtInftyContinuousMap X ℂ := ⟨χ, χ_tendsto⟩

lemma p₀_apply (x : X) : p₀ x = if x = x₀ then 1 else 0 := rfl

-- test function: 0 on the isolated point, tent map on ℝ
def gmap : C(X, ℂ) := ⟨Sum.elim (fun _ => (0:ℂ)) (fun t => ((max 0 (1 - |t|) : ℝ) : ℂ)), by
  rw [continuous_sum_dom]
  constructor
  · exact continuous_const
  · fun_prop⟩

lemma g_tendsto : Tendsto (gmap : X → ℂ) (cocompact X) (𝓝 0) := by
  intro U hU
  obtain ⟨V, hVU, -, hV0⟩ := mem_nhds_iff.mp hU
  rw [mem_map, Filter.mem_cocompact]
  refine ⟨Sum.inr '' Set.Icc (-1) 1, (isCompact_Icc).image continuous_inr, ?_⟩
  intro x hx
  rw [Set.mem_preimage]
  rcases x with _ | t
  · have h0 : gmap (Sum.inl ()) = 0 := rfl
    rw [h0]
    exact hVU hV0
  · have ht : t ∉ Set.Icc (-1) 1 := fun h => hx ⟨t, h, rfl⟩
    simp only [Set.mem_Icc, not_and] at ht
    have h1 : 1 - |t| ≤ 0 := by
      by_cases h1 : -1 ≤ t
      · have h2 : ¬ t ≤ 1 := ht h1
        rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    have h2 : max 0 (1 - |t|) = 0 := max_eq_left h1
    have h0 : gmap (Sum.inr t) = 0 := by
      have h : gmap (Sum.inr t) = ((max 0 (1 - |t|) : ℝ) : ℂ) := rfl
      rw [h, h2]; simp
    rw [h0]
    exact hVU hV0

def g : ZeroAtInftyContinuousMap X ℂ := ⟨gmap, g_tendsto⟩

lemma g_inr_zero : g (Sum.inr 0) = 1 := by
  have : g (Sum.inr 0) = ((max 0 (1 - |(0:ℝ)|) : ℝ) : ℂ) := rfl
  simp [this]

/-! ### compactness of superlevel sets from vanishing at infinity -/

lemma isCompact_setOf (f : ZeroAtInftyContinuousMap X ℂ) {ε : ℝ} (hε : 0 < ε) :
    IsCompact {x : X | ε ≤ ‖f x‖} := by
  have hb : Metric.ball (0:ℂ) ε ∈ 𝓝 0 := Metric.ball_mem_nhds 0 hε
  have hmem := f.zero_at_infty' hb
  rw [mem_map, Filter.mem_cocompact] at hmem
  obtain ⟨t, ht, hts⟩ := hmem
  refine ht.of_isClosed_subset (isClosed_le continuous_const f.continuous.norm) ?_
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  by_contra hxt
  have hball := hts hxt
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, sub_zero] at hball
  exact absurd (hx.trans_lt hball) (lt_irrefl _)

/-! ### idempotents are 0/1-valued -/

lemma eq_one_or_zero (p : ZeroAtInftyContinuousMap X ℂ) (hp : p * p = p) (x : X) :
    p x = 0 ∨ p x = 1 := by
  have h : (p * p) x = p x := by rw [hp]
  rw [mul_apply] at h
  rcases mul_eq_zero.mp (by linear_combination h : p x * (p x - 1) = 0) with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linear_combination h1)

/-! ### every nonzero idempotent is p₀ -/

lemma proj_eq (p : ZeroAtInftyContinuousMap X ℂ) (hp : p * p = p) (hne : p ≠ 0) : p = p₀ := by
  have hval : ∀ x, p x = 0 ∨ p x = 1 := fun x => eq_one_or_zero p hp x
  set S : Set X := {x | p x = 1} with hSdef
  have hS_clopen : IsClopen S := by
    have h1 : IsClosed (p ⁻¹' {(1:ℂ)}) := isClosed_singleton.preimage p.continuous
    have h0 : IsClosed (p ⁻¹' {(0:ℂ)}) := isClosed_singleton.preimage p.continuous
    have heq1 : S = p ⁻¹' {(1:ℂ)} := by ext x; simp [hSdef]
    have heq0 : S = (p ⁻¹' {(0:ℂ)})ᶜ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, hSdef,
        Set.mem_setOf_eq]
      rcases hval x with h | h <;> simp [h]
    exact ⟨by rw [heq1]; exact h1, by rw [heq0]; exact h0.isOpen_compl⟩
  have hS_compact : IsCompact S := by
    have h := isCompact_setOf p (by norm_num : (0:ℝ) < 1/2)
    have heq : {x : X | (1/2:ℝ) ≤ ‖p x‖} = S := by
      ext x
      rcases hval x with h | h <;> simp [h, hSdef, norm_zero, norm_one] <;> norm_num
    rw [heq] at h
    exact h
  have hT : IsClopen (Sum.inr ⁻¹' S) := hS_clopen.preimage continuous_inr
  rcases Set.eq_empty_or_nonempty (Sum.inr ⁻¹' S) with hE | hne'
  · -- S ⊆ {x₀}
    have hsub : S ⊆ {x₀} := by
      intro x hx
      rcases x with _ | t
      · exact Set.mem_singleton _
      · exact absurd (Set.mem_preimage.mpr hx) (by rw [hE]; simp)
    rcases Set.eq_empty_or_nonempty S with hE2 | hSne
    · exfalso; apply hne; ext x
      rcases hval x with h | h
      · exact h
      · exfalso
        have hxS : x ∈ S := h
        rw [hE2] at hxS
        simp at hxS
    · obtain ⟨x, hx⟩ := hSne
      have hx0 : x = x₀ := Set.subset_singleton_iff.mp hsub x hx
      have hS2 : S = {x₀} := by
        ext y
        constructor
        · intro hy; exact Set.mem_singleton_iff.mpr (Set.subset_singleton_iff.mp hsub y hy)
        · intro hy
          rw [Set.mem_singleton_iff] at hy
          rw [hy]; rw [← hx0]; exact hx
      ext x
      rcases hval x with h | h
      · have hx : x ≠ x₀ := by
          intro hx
          have hxS : x ∈ S := by rw [hS2, Set.mem_singleton_iff]; exact hx
          have h1 : p x = 1 := hxS
          rw [h] at h1
          exact zero_ne_one h1
        rw [h, p₀_apply, if_neg hx]
      · have hx : x = x₀ := by
          have hxS : x ∈ S := h
          rw [hS2, Set.mem_singleton_iff] at hxS
          exact hxS
        rw [h, p₀_apply, if_pos hx]
  · -- range inr ⊆ S, leads to ℝ compact, contradiction
    obtain ⟨t, ht⟩ := hne'
    have hsub : (Set.univ : Set ℝ) ⊆ Sum.inr ⁻¹' S :=
      isPreconnected_univ.subset_isClopen hT ⟨t, Set.mem_univ _, ht⟩
    have hrange : Set.range (Sum.inr : ℝ → X) ⊆ S := by
      rintro x ⟨t, rfl⟩; exact hsub (Set.mem_univ t)
    have hrange_closed : IsClosed (Set.range (Sum.inr : ℝ → X)) := by
      have h2 : IsClosed ({x₀} : Set X) := isClosed_singleton
      have h3 : Set.range (Sum.inr : ℝ → X) = {x₀}ᶜ := by
        ext x
        rcases x with _ | t
        · simp [x₀, Set.mem_range]
        · simp [x₀, Set.mem_range]
      rw [h3, isClosed_compl_iff]
      have h4 : ({x₀} : Set X) = Set.range (Sum.inl : Unit → X) := by
        ext x
        simp only [Set.mem_singleton_iff, Set.mem_range]
        constructor
        · intro h; exact ⟨(), h.symm⟩
        · rintro ⟨y, rfl⟩; simp [x₀]
      rw [h4, ← Set.image_univ]
      exact isOpenMap_inl _ isOpen_univ
    have hrange_compact : IsCompact (Set.range (Sum.inr : ℝ → X)) :=
      hS_compact.of_isClosed_subset hrange_closed hrange
    have hpr_cont : Continuous (Sum.elim (fun _ => (0:ℝ)) id : X → ℝ) := by
      rw [continuous_sum_dom]; exact ⟨continuous_const, continuous_id⟩
    have himg : (Sum.elim (fun _ => (0:ℝ)) id : X → ℝ) '' Set.range (Sum.inr : ℝ → X)
        = Set.univ := by
      ext r
      simp only [Set.mem_image, Set.mem_range, Set.mem_univ, iff_true]
      exact ⟨Sum.inr r, ⟨r, rfl⟩, rfl⟩
    have hcomp : IsCompact (Set.univ : Set ℝ) := by
      rw [← himg]; exact hrange_compact.image hpr_cont
    exact absurd (isCompact_univ_iff.mp hcomp) (not_compactSpace_iff.mpr inferInstance)

/-! ### p₀ is a nontrivial projection -/

lemma p₀_selfadjoint : IsSelfAdjoint p₀ := by
  ext x
  rw [star_apply, p₀_apply]
  by_cases h : x = x₀ <;> simp [h]

lemma p₀_idem : p₀ * p₀ = p₀ := by
  ext x
  rw [mul_apply, p₀_apply]
  by_cases h : x = x₀ <;> simp [h]

lemma p₀_ne_zero : p₀ ≠ 0 := by
  intro h
  have h2 := DFunLike.congr_fun h x₀
  have h3 : (0 : ZeroAtInftyContinuousMap X ℂ) x₀ = 0 := rfl
  rw [p₀_apply, if_pos rfl, h3] at h2
  exact one_ne_zero h2

lemma p₀_not_unit : ¬ (∀ a : ZeroAtInftyContinuousMap X ℂ, p₀ * a = a ∧ a * p₀ = a) := by
  intro h
  obtain ⟨h1, -⟩ := h g
  have h2 := DFunLike.congr_fun h1 (Sum.inr 0)
  rw [mul_apply, p₀_apply, if_neg (by simp [x₀]), g_inr_zero] at h2
  simp at h2

/-! ### the algebra is commutative, M₂(ℂ) is not -/

lemma comm_alg (a b : ZeroAtInftyContinuousMap X ℂ) : a * b = b * a := by
  ext x
  rw [mul_apply, mul_apply, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_378422.main := by
  refine ⟨ZeroAtInftyContinuousMap X ℂ, inferInstance, ?_⟩
  intro P
  have hnoiso : ¬ ∃ f : NonUnitalStarAlgHom ℂ (ZeroAtInftyContinuousMap X ℂ)
      (Matrix (Fin 2) (Fin 2) ℂ), Function.Bijective f := by
    intro h
    obtain ⟨f, hbij⟩ := h
    have hcomm2 : ∀ m n : Matrix (Fin 2) (Fin 2) ℂ, m * n = n * m := by
      intro m n
      obtain ⟨a, ha⟩ := hbij.surjective m
      obtain ⟨b, hb⟩ := hbij.surjective n
      rw [← ha, ← hb, ← map_mul, ← map_mul, comm_alg a b]
    have hne : (!![1,0;0,0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0,1;0,0] ≠ !![0,1;0,0] * !![1,0;0,0] := by
      intro hc
      have h01 := congrFun (congrFun hc 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    exact hne (hcomm2 !![1,0;0,0] !![0,1;0,0])
  have hP : P = {p₀} := by
    ext p
    constructor
    · rintro ⟨-, hid, hne, -⟩
      exact proj_eq p hid hne
    · rintro rfl
      exact ⟨p₀_selfadjoint, p₀_idem, p₀_ne_zero, p₀_not_unit⟩
  rw [hP]
  exact ⟨hnoiso, ⟨p₀, rfl⟩, isCompact_singleton, isConnected_singleton⟩
