import OMAStatements.S_mo_223869

open OMA.S_mo_223869
open Set

private def gg {Y : Type*} {m : ℕ} (f : Fin m → Y → ℝ) (c : Fin m → ℝ) (x : Y) : ℝ :=
  |∑ j, c j * f j x|

private def Sset {Y : Type*} (X : Set Y) {m : ℕ} (f : Fin m → Y → ℝ) : Set ℝ :=
  {t | ∃ c : Weights m, ∀ x : X, t ≤ |mix c (fun j => f j x)|}

private def Cset {Y : Type*} (X : Set Y) {m : ℕ} (f : Fin m → Y → ℝ) (t : ℝ) : Set (Fin m → ℝ) :=
  {c | ∀ x : X, t ≤ gg f c x}

private def Eset {Y : Type} (X : Set Y) {m : ℕ} (f : Fin m → Y → ℝ) (t : ℝ) (F : Finset X) :
    Set (Fin m → ℝ) :=
  stdSimplex ℝ (Fin m) ∩ {c | ∀ x ∈ F, t ≤ gg f c x}

private lemma signLP_iff {m : ℕ} {I : Type} (A : I → Fin m → ℝ) (t : ℝ) :
    signLP A t ↔ ∃ c : Weights m, ∀ i, t ≤ |mix c (A i)| := by
  constructor
  · rintro ⟨sign, c, h⟩
    refine ⟨c, fun i => ?_⟩
    by_cases hs : sign i
    · have h' := h i
      rw [if_pos hs] at h'
      exact le_trans h' (le_abs_self _)
    · have h' := h i
      rw [if_neg hs] at h'
      exact le_trans h' (neg_le_abs _)
  · rintro ⟨c, h⟩
    refine ⟨fun i => decide (0 ≤ mix c (A i)), c, fun i => ?_⟩
    dsimp only
    by_cases hz : 0 ≤ mix c (A i)
    · rw [if_pos (decide_eq_true hz)]
      have h' := h i
      rw [abs_of_nonneg hz] at h'
      exact h'
    · have hn : ¬ (0 ≤ mix c (A i)) := hz
      rw [if_neg (by rw [decide_eq_false hn]; exact Bool.false_ne_true)]
      have h' := h i
      rw [abs_of_neg (lt_of_not_ge hz)] at h'
      exact h'

private lemma core {Y : Type} [TopologicalSpace Y] {X : Set Y} (hX : IsCompact X)
    (hXne : X.Nonempty) (m : ℕ) [NeZero m] (f : Fin m → Y → ℝ) (hf : ∀ j, ContinuousOn (f j) X) :
    ∃ (c : Weights m) (x0 : X), ∀ t : ℝ,
      (t ≤ |mix c (fun j => f j x0)| ↔
          ∀ F : Finset X, signLP (fun k : F => fun j => f j k.val.val) t) ∧
      (t ≤ |mix c (fun j => f j x0)| ↔ ∀ x : X, t ≤ |mix c (fun j => f j x)|) := by
  classical
  have hgc : ∀ x : Y, Continuous (fun c : Fin m → ℝ => gg f c x) := by
    intro x
    unfold gg
    exact continuous_abs.comp
      (continuous_finsetSum _ (fun j _ => (continuous_apply j).mul continuous_const))
  have hgx : ∀ c : Fin m → ℝ, ContinuousOn (fun x : Y => gg f c x) X := by
    intro c
    unfold gg
    exact continuous_abs.comp_continuousOn
      (continuousOn_finsetSum _ (fun j _ => continuous_const.continuousOn.mul (hf j)))
  have hS0c : IsCompact (stdSimplex ℝ (Fin m)) := isCompact_stdSimplex _ _
  have hS0cl : IsClosed (stdSimplex ℝ (Fin m)) := isClosed_stdSimplex ℝ (Fin m)
  have hS0ne : (stdSimplex ℝ (Fin m)).Nonempty := by
    obtain ⟨i⟩ : Nonempty (Fin m) := inferInstance
    exact ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩
  have hneg : (-1:ℝ) ∈ Sset X f := by
    obtain ⟨i⟩ : Nonempty (Fin m) := inferInstance
    refine ⟨⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩, fun x => ?_⟩
    have h0 : (0:ℝ) ≤ |mix (⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩ : Weights m)
        (fun j => f j x)| := abs_nonneg _
    linarith
  have hSne : (Sset X f).Nonempty := ⟨-1, hneg⟩
  obtain ⟨x1, hx1⟩ := hXne
  set M : ℝ := ∑ j, |f j x1| with hM
  have hBdd : BddAbove (Sset X f) := by
    refine ⟨M, ?_⟩
    rintro t ⟨c, hc⟩
    have h0 := hc ⟨x1, hx1⟩
    have hc0 : ∀ j, (0:ℝ) ≤ c.val j := fun j => stdSimplex.zero_le c j
    have hc1 : ∀ j, c.val j ≤ 1 := fun j => (mem_Icc_of_mem_stdSimplex c.2 j).2
    have e1 : |mix c (fun j => f j x1)| = |∑ j, c.val j * f j x1| := rfl
    calc t ≤ |mix c (fun j => f j x1)| := h0
      _ = |∑ j, c.val j * f j x1| := e1
      _ ≤ ∑ j, |c.val j * f j x1| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, c.val j * |f j x1| := by
          exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hc0 j)]
      _ ≤ ∑ j, 1 * |f j x1| :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc1 j) (abs_nonneg _)
      _ = M := by rw [hM]; simp
  have hCcl : ∀ t : ℝ, IsClosed (Cset X f t) := by
    intro t
    have e : Cset X f t = ⋂ x : X, (fun c : Fin m → ℝ => gg f c x.val) ⁻¹' Set.Ici t := by
      ext c
      simp only [Cset, mem_setOf_eq, mem_iInter, mem_preimage, mem_Ici]
    rw [e]
    exact isClosed_iInter fun x => IsClosed.preimage (hgc x.val) isClosed_Ici
  have hCt : ∀ t : ℝ, t < sSup (Sset X f) → (stdSimplex ℝ (Fin m) ∩ Cset X f t).Nonempty := by
    intro t ht
    obtain ⟨s, hsS, hts⟩ := exists_lt_of_lt_csSup hSne ht
    obtain ⟨c, hc⟩ := hsS
    refine ⟨c.val, c.2, ?_⟩
    show ∀ x : X, t ≤ gg f c.val x
    intro x
    have h1 : s ≤ |mix c (fun j => f j x)| := hc x
    have h2 : |mix c (fun j => f j x)| = gg f c.val x := rfl
    rw [h2] at h1
    linarith
  -- extract cs from the intersection over all t < sSup S
  have hDdir : Directed (fun a b => a ⊇ b) (fun i : {t : ℝ // t < sSup (Sset X f)} =>
      stdSimplex ℝ (Fin m) ∩ Cset X f i.val) := by
    intro i j
    refine ⟨⟨max i.val j.val, max_lt i.2 j.2⟩, ?_, ?_⟩
    · intro c hc
      have h2 : ∀ x : X, max i.val j.val ≤ gg f c x := by
        have h := hc.2
        simp only [Cset, mem_setOf_eq] at h
        exact h
      show c ∈ stdSimplex ℝ (Fin m) ∩ Cset X f i.val
      refine ⟨hc.1, ?_⟩
      show ∀ x : X, i.val ≤ gg f c x
      intro x
      exact le_trans (le_max_left _ _) (h2 x)
    · intro c hc
      have h2 : ∀ x : X, max i.val j.val ≤ gg f c x := by
        have h := hc.2
        simp only [Cset, mem_setOf_eq] at h
        exact h
      show c ∈ stdSimplex ℝ (Fin m) ∩ Cset X f j.val
      refine ⟨hc.1, ?_⟩
      show ∀ x : X, j.val ≤ gg f c x
      intro x
      exact le_trans (le_max_right _ _) (h2 x)
  have hDne : ∀ i : {t : ℝ // t < sSup (Sset X f)},
      (stdSimplex ℝ (Fin m) ∩ Cset X f i.val).Nonempty := fun i => hCt i.val i.2
  have hDcomp : ∀ i : {t : ℝ // t < sSup (Sset X f)},
      IsCompact (stdSimplex ℝ (Fin m) ∩ Cset X f i.val) :=
    fun i => hS0c.inter_right (hCcl i.val)
  have hDcl : ∀ i : {t : ℝ // t < sSup (Sset X f)},
      IsClosed (stdSimplex ℝ (Fin m) ∩ Cset X f i.val) :=
    fun i => IsClosed.inter hS0cl (hCcl i.val)
  have hDine : Nonempty {t : ℝ // t < sSup (Sset X f)} := by
    have h1 : (-1:ℝ) ≤ sSup (Sset X f) := le_csSup hBdd hneg
    exact ⟨⟨-2, by linarith⟩⟩
  obtain ⟨cs, hcs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun i : {t : ℝ // t < sSup (Sset X f)} => stdSimplex ℝ (Fin m) ∩ Cset X f i.val)
    hDdir hDne hDcomp hDcl
  have hle1 : (-1:ℝ) ≤ sSup (Sset X f) := le_csSup hBdd hneg
  have hcsmem : cs ∈ stdSimplex ℝ (Fin m) := (Set.mem_iInter.1 hcs ⟨-2, by linarith⟩).1
  have hcsC : ∀ t : ℝ, t < sSup (Sset X f) → ∀ x : X, t ≤ gg f cs x := by
    intro t ht x
    have h2 : ∀ x : X, t ≤ gg f cs x := by
      have h := (Set.mem_iInter.1 hcs ⟨t, ht⟩).2
      simp only [Cset, mem_setOf_eq] at h
      exact h
    exact h2 x
  have hTle : ∀ x : X, sSup (Sset X f) ≤ gg f cs x := by
    intro x
    by_contra h
    push_neg at h
    obtain ⟨t, h1, h2⟩ := exists_between h
    have h3 := hcsC t h2 x
    linarith
  obtain ⟨x0, hx0, hmin⟩ := hX.exists_isMinOn ⟨x1, hx1⟩ (hgx cs)
  have hmin' : ∀ x : X, gg f cs x0 ≤ gg f cs x := fun x => hmin x.2
  have hEq : gg f cs x0 = sSup (Sset X f) := by
    apply le_antisymm
    · have hmem : gg f cs x0 ∈ Sset X f := by
        refine ⟨⟨cs, hcsmem⟩, fun x => ?_⟩
        have e : |mix (⟨cs, hcsmem⟩ : Weights m) (fun j => f j x)| = gg f cs x := rfl
        rw [e]
        exact hmin' x
      exact le_csSup hBdd hmem
    · exact hTle ⟨x0, hx0⟩
  refine ⟨⟨cs, hcsmem⟩, ⟨x0, hx0⟩, ?_⟩
  intro t
  have e0 : |mix (⟨cs, hcsmem⟩ : Weights m) (fun j => f j (⟨x0, hx0⟩ : X))| = gg f cs x0 := rfl
  constructor
  · constructor
    · intro ht F
      have hF' : signLP (fun k : F => fun j => f j k.val.val) t := by
        rw [signLP_iff]
        refine ⟨⟨cs, hcsmem⟩, fun k => ?_⟩
        have e : |mix (⟨cs, hcsmem⟩ : Weights m) (fun j => f j k.val.val)| = gg f cs k.val.val := rfl
        rw [e]
        have h1 : t ≤ gg f cs x0 := by rw [← e0]; exact ht
        have h2 := hmin' k.val
        linarith
      exact hF'
    · intro hF
      have htS : t ∈ Sset X f := by
        have hEdir : Directed (fun a b => a ⊇ b) (fun F : Finset X => Eset X f t F) := by
          intro F G
          refine ⟨F ∪ G, ?_, ?_⟩
          · intro c hc
            have h2 : ∀ x ∈ F ∪ G, t ≤ gg f c x := by
              have h := hc.2
              simp only [Eset, mem_inter_iff, mem_setOf_eq] at h
              exact h
            show c ∈ Eset X f t F
            refine ⟨hc.1, fun x hx => h2 x (Finset.mem_union_left G hx)⟩
          · intro c hc
            have h2 : ∀ x ∈ F ∪ G, t ≤ gg f c x := by
              have h := hc.2
              simp only [Eset, mem_inter_iff, mem_setOf_eq] at h
              exact h
            show c ∈ Eset X f t G
            refine ⟨hc.1, fun x hx => h2 x (Finset.mem_union_right F hx)⟩
        have hEne : ∀ F : Finset X, (Eset X f t F).Nonempty := by
          intro F
          have hF' : signLP (fun k : F => fun j => f j k.val.val) t := hF F
          rw [signLP_iff] at hF'
          obtain ⟨c, hc⟩ := hF'
          refine ⟨c.val, c.2, fun x hx => ?_⟩
          have h2 := hc ⟨x, hx⟩
          have e : |mix c (fun j => f j (⟨x, hx⟩ : F).val.val)| = gg f c.val x := rfl
          rw [e] at h2
          exact h2
        have hEcl' : ∀ F : Finset X, IsClosed {c : Fin m → ℝ | ∀ x ∈ F, t ≤ gg f c x} := by
          intro F
          have e : {c : Fin m → ℝ | ∀ x ∈ F, t ≤ gg f c x}
              = ⋂ x ∈ F, (fun c : Fin m → ℝ => gg f c x) ⁻¹' Set.Ici t := by
            ext c
            simp only [mem_setOf_eq, mem_iInter, mem_preimage, mem_Ici]
          rw [e]
          exact isClosed_biInter fun x _ => IsClosed.preimage (hgc x) isClosed_Ici
        have hEcl : ∀ F : Finset X, IsClosed (Eset X f t F) := by
          intro F
          show IsClosed (stdSimplex ℝ (Fin m) ∩ {c | ∀ x ∈ F, t ≤ gg f c x})
          exact IsClosed.inter hS0cl (hEcl' F)
        have hEcomp : ∀ F : Finset X, IsCompact (Eset X f t F) := by
          intro F
          show IsCompact (stdSimplex ℝ (Fin m) ∩ {c | ∀ x ∈ F, t ≤ gg f c x})
          exact hS0c.inter_right (hEcl' F)
        obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
          (fun F : Finset X => Eset X f t F) hEdir hEne hEcomp hEcl
        have hc0 : c ∈ Eset X f t ∅ := Set.mem_iInter.1 hc ∅
        have hcs1 : ∀ x ∈ (∅ : Finset X), t ≤ gg f c x := by
          have h := hc0.2
          simp only [Eset, mem_inter_iff, mem_setOf_eq] at h
          exact h
        refine ⟨⟨c, hc0.1⟩, fun x => ?_⟩
        have hcx : c ∈ Eset X f t {x} := Set.mem_iInter.1 hc {x}
        have h2 := hcx.2
        simp only [Eset, mem_inter_iff, mem_setOf_eq] at h2
        have e : |mix (⟨c, hc0.1⟩ : Weights m) (fun j => f j x)| = gg f c x := rfl
        rw [e]
        exact h2 x (Finset.mem_singleton_self x)
      have h1 : t ≤ sSup (Sset X f) := le_csSup hBdd htS
      rw [e0, hEq]
      exact h1
  · constructor
    · intro ht x
      have e : |mix (⟨cs, hcsmem⟩ : Weights m) (fun j => f j x)| = gg f cs x := rfl
      rw [e]
      have h1 : t ≤ gg f cs x0 := by rw [← e0]; exact ht
      have h2 := hmin' x
      linarith
    · intro h
      rw [e0]
      exact h ⟨x0, hx0⟩


theorem OMA.solution : type_of% @OMA.S_mo_223869.main := by
  refine ⟨?_, ?_⟩
  · intro n m _ _ A
    obtain ⟨c, x0, hcore⟩ := core (X := (univ : Set (Fin n))) (Set.Finite.isCompact finite_univ)
      (univ_nonempty) m (fun j i => A i j) (fun j => continuous_of_discreteTopology.continuousOn)
    refine ⟨c, x0.val, fun t => ?_⟩
    have h1 := (hcore t).1
    have h2 := (hcore t).2
    have bridge : signLP A t ↔ ∀ F : Finset (univ : Set (Fin n)),
        signLP (fun k : F => fun j => A k.val.val j) t := by
      constructor
      · intro h F
        rcases h with ⟨sign, c', hc⟩
        exact ⟨fun k => sign k.val.val, c', fun k => hc k.val⟩
      · intro h
        rcases h Finset.univ with ⟨sign, c', hc⟩
        exact ⟨fun i => sign ⟨⟨i, mem_univ i⟩, Finset.mem_univ _⟩, c', fun i => hc ⟨⟨i, mem_univ i⟩, Finset.mem_univ _⟩⟩
    constructor
    · rw [bridge]
      exact h1
    · constructor
      · intro ht k
        exact h2.mp ht ⟨k, mem_univ k⟩
      · intro h
        exact h2.mpr (fun x => h x.val)
  · intro d m _ X hX hXne f hf
    exact core hX hXne m f (fun j => (hf j).continuousOn)
