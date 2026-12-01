import OMAStatements.S_mo_498868

open Set
open OMA.S_mo_498868

variable {X : Type*} [TopologicalSpace X]

/-- A good family of second-player moves at a legal history `p`: the moves are legal,
their `σ`-answers are pairwise disjoint, and their union is dense in `σ p`. -/
def GoodFam (σ : List (Set X) → Set X) (p : List (Set X)) (A : Set (Set X)) : Prop :=
  (∀ V ∈ A, IsOpen V ∧ V.Nonempty ∧ V ⊆ σ p) ∧
  (∀ V ∈ A, ∀ W ∈ A, V ≠ W → Disjoint (σ (V :: p)) (σ (W :: p))) ∧
  ∀ O : Set X, IsOpen O → O.Nonempty → O ⊆ σ p → ∃ V ∈ A, (O ∩ σ (V :: p)).Nonempty

theorem exists_goodFam (σ : List (Set X) → Set X) (hσ : IsStrategy σ) {p : List (Set X)}
    (hp : Legal σ p) : ∃ A : Set (Set X), GoodFam σ p A := by
  set S : Set (Set X) := {V | IsOpen V ∧ V.Nonempty ∧ V ⊆ σ p} with hS
  set P : Set (Set X) → Prop := fun A =>
    A ⊆ S ∧ ∀ V ∈ A, ∀ W ∈ A, V ≠ W → Disjoint (σ (V :: p)) (σ (W :: p)) with hP
  have hchain : ∀ c ⊆ {A | P A}, IsChain (· ≤ ·) c → ∃ ub, P ub ∧ ∀ A ∈ c, A ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ?_, fun A hA => subset_sUnion_of_mem hA⟩
    refine ⟨?_, ?_⟩
    · intro V hV
      rcases hV with ⟨A, hA, hV⟩
      exact (hc hA).1 hV
    · intro V hV W hW hne
      rcases hV with ⟨A, hA, hV⟩
      rcases hW with ⟨B, hB, hW⟩
      rcases eq_or_ne A B with rfl | hAB
      · exact (hc hA).2 V hV W hW hne
      · rcases hch hA hB hAB with h | h
        · exact (hc hB).2 V (h hV) W hW hne
        · exact (hc hA).2 V hV W (h hW) hne
  obtain ⟨A, hAmax⟩ := zorn_subset {A | P A} hchain
  have hPA : P A := hAmax.1
  refine ⟨A, ?_, hPA.2, ?_⟩
  · intro V hV; exact hPA.1 hV
  · intro O hO hOne hOsub
    by_contra hcon
    push Not at hcon
    have hOA : ∀ V ∈ A, O ∩ σ (V :: p) = ∅ := by
      intro V hV
      simpa using hcon V hV
    have hlegalO : Legal σ (O :: p) := ⟨hp, hO, hOne, hOsub⟩
    have hstratO := hσ (O :: p) hlegalO
    have hsubO : σ (O :: p) ⊆ O := hstratO.2.2 O p rfl
    have hneO : (σ (O :: p)).Nonempty := hstratO.2.1
    have hPA' : P (insert O A) := by
      refine ⟨?_, ?_⟩
      · intro V hV
        rw [Set.mem_insert_iff] at hV
        rcases hV with hV | hV
        · rw [hV]; exact ⟨hO, hOne, hOsub⟩
        · exact hPA.1 hV
      · intro V hV W hW hne
        rw [Set.mem_insert_iff] at hV hW
        rcases hV with hV | hV <;> rcases hW with hW | hW
        · exact absurd (hV.trans hW.symm) hne
        · rw [hV, disjoint_iff_inter_eq_empty]
          have h1 := hOA W hW
          have h2 : σ (O :: p) ∩ σ (W :: p) ⊆ O ∩ σ (W :: p) :=
            inter_subset_inter hsubO (Subset.refl _)
          exact eq_empty_of_subset_empty (h2.trans (by rw [h1]))
        · rw [hW, disjoint_iff_inter_eq_empty, inter_comm]
          have h1 := hOA V hV
          have h2 : σ (O :: p) ∩ σ (V :: p) ⊆ O ∩ σ (V :: p) :=
            inter_subset_inter hsubO (Subset.refl _)
          exact eq_empty_of_subset_empty (h2.trans (by rw [h1]))
        · exact hPA.2 V hV W hW hne
    have hsub' : A ⊆ insert O A := subset_insert O A
    have hle := hAmax.2 hPA' hsub'
    have hOA' : O ∈ A := hle (Set.mem_insert O A)
    have h1 := hOA O hOA'
    have h2 : σ (O :: p) ⊆ O ∩ σ (O :: p) := fun x hx => ⟨hsubO hx, hx⟩
    rw [h1] at h2
    exact hneO.ne_empty (eq_empty_of_subset_empty h2)

open Classical in
noncomputable def famOf (σ : List (Set X) → Set X) (hσ : IsStrategy σ) (p : List (Set X)) :
    Set (Set X) :=
  if h : Legal σ p then (exists_goodFam σ hσ h).choose else ∅

theorem famOf_spec (σ : List (Set X) → Set X) (hσ : IsStrategy σ) {p : List (Set X)}
    (hp : Legal σ p) : GoodFam σ p (famOf σ hσ p) := by
  unfold famOf
  rw [dif_pos hp]
  exact (exists_goodFam σ hσ hp).choose_spec

theorem sigma_child_subset (σ : List (Set X) → Set X) (hσ : IsStrategy σ) {p : List (Set X)}
    (hpL : Legal σ p) {V : Set X} (hV : V ∈ famOf σ hσ p) : σ (V :: p) ⊆ σ p := by
  have hL : Legal σ (V :: p) := ⟨hpL, (famOf_spec σ hσ hpL).1 V hV⟩
  exact ((hσ (V :: p) hL).2.2 V p rfl).trans ((famOf_spec σ hσ hpL).1 V hV).2.2

noncomputable def nodesOf (σ : List (Set X) → Set X) (hσ : IsStrategy σ) : ℕ → Set (List (Set X))
  | 0 => {[]}
  | n + 1 => ⋃ p ∈ nodesOf σ hσ n, (fun V => V :: p) '' famOf σ hσ p

theorem mem_nodesOf_zero {σ : List (Set X) → Set X} {hσ : IsStrategy σ} {p : List (Set X)} :
    p ∈ nodesOf σ hσ 0 ↔ p = [] := by
  simp [nodesOf]

theorem mem_nodesOf_succ {σ : List (Set X) → Set X} {hσ : IsStrategy σ} {n : ℕ}
    {p : List (Set X)} :
    p ∈ nodesOf σ hσ (n + 1) ↔ ∃ q ∈ nodesOf σ hσ n, ∃ V ∈ famOf σ hσ q, V :: q = p := by
  simp [nodesOf]

theorem legal_nodesOf (σ : List (Set X) → Set X) (hσ : IsStrategy σ) :
    ∀ n p, p ∈ nodesOf σ hσ n → Legal σ p := by
  intro n
  induction n with
  | zero => intro p hp; rw [mem_nodesOf_zero] at hp; rw [hp]; trivial
  | succ n ih =>
    intro p hp
    rw [mem_nodesOf_succ] at hp
    rcases hp with ⟨q, hq, V, hV, rfl⟩
    have hqL := ih q hq
    obtain ⟨hVo, hVn, hVs⟩ := (famOf_spec σ hσ hqL).1 V hV
    exact ⟨hqL, hVo, hVn, hVs⟩

noncomputable def WOf (σ : List (Set X) → Set X) (hσ : IsStrategy σ) (n : ℕ) : Set X :=
  ⋃ p ∈ nodesOf σ hσ n, σ p

theorem mem_WOf {σ : List (Set X) → Set X} {hσ : IsStrategy σ} {n : ℕ} {x : X} :
    x ∈ WOf σ hσ n ↔ ∃ p ∈ nodesOf σ hσ n, x ∈ σ p := by
  simp [WOf]

theorem isOpen_WOf (σ : List (Set X) → Set X) (hσ : IsStrategy σ) (n : ℕ) :
    IsOpen (WOf σ hσ n) := by
  rw [WOf]
  exact isOpen_biUnion fun p hp => (hσ p (legal_nodesOf σ hσ n p hp)).1

theorem dense_WOf (σ : List (Set X) → Set X) (hσ : IsStrategy σ) :
    ∀ n O, IsOpen O → O.Nonempty → O ⊆ WOf σ hσ n → (O ∩ WOf σ hσ (n + 1)).Nonempty := by
  intro n O hO hOne hsub
  obtain ⟨x, hxO⟩ := hOne
  obtain ⟨p, hp, hx⟩ := (mem_WOf).mp (hsub hxO)
  have hpL := legal_nodesOf σ hσ n p hp
  have hOpp : IsOpen (O ∩ σ p) := hO.inter ((hσ p hpL).1)
  have hOnep : (O ∩ σ p).Nonempty := ⟨x, hxO, hx⟩
  obtain ⟨V, hV, hne⟩ := (famOf_spec σ hσ hpL).2.2 (O ∩ σ p) hOpp hOnep inter_subset_right
  obtain ⟨y, ⟨hyO, -⟩, hyV⟩ := hne
  refine ⟨y, hyO, ?_⟩
  rw [mem_WOf]
  have hmem : V :: p ∈ nodesOf σ hσ (n + 1) := by
    rw [mem_nodesOf_succ]
    exact ⟨p, hp, V, hV, rfl⟩
  exact ⟨V :: p, hmem, hyV⟩

theorem dense_WOf_chain (σ : List (Set X) → Set X) (hσ : IsStrategy σ) :
    ∀ n O, IsOpen O → O.Nonempty → O ⊆ WOf σ hσ 0 → (O ∩ WOf σ hσ n).Nonempty := by
  intro n
  induction n with
  | zero =>
    intro O hO hOne hsub
    obtain ⟨x, hx⟩ := hOne
    exact ⟨x, hx, hsub hx⟩
  | succ n ih =>
    intro O hO hOne hsub
    obtain ⟨y, hyO, hyWn⟩ := ih O hO hOne hsub
    obtain ⟨z, ⟨hzO, -⟩, hzWn1⟩ := dense_WOf σ hσ n (O ∩ WOf σ hσ n)
      (hO.inter (isOpen_WOf σ hσ n)) ⟨y, hyO, hyWn⟩ inter_subset_right
    exact ⟨z, hzO, hzWn1⟩

theorem OMA.solution : type_of% @OMA.S_mo_498868.main := by
  intro X _ _ _
  rintro ⟨σ, hσ, hwins⟩
  obtain ⟨hopen0, hne0, -⟩ := hσ [] trivial
  have hW0 : WOf σ hσ 0 = σ [] := by
    ext x; simp [mem_WOf, mem_nodesOf_zero]
  have hopenW0 : IsOpen (WOf σ hσ 0) := by rw [hW0]; exact hopen0
  have hneW0 : (WOf σ hσ 0).Nonempty := by rw [hW0]; exact hne0
  set G : ℕ → Set X := fun n => WOf σ hσ (n + 1) ∪ (closure (WOf σ hσ 0))ᶜ with hG
  have hGopen : ∀ n, IsOpen (G n) := fun n =>
    (isOpen_WOf σ hσ (n + 1)).union (isOpen_compl_iff.mpr isClosed_closure)
  have hGdense : ∀ n, Dense (G n) := by
    intro n
    rw [dense_iff_inter_open]
    intro O hO hOne
    by_cases h : (O ∩ WOf σ hσ 0).Nonempty
    · obtain ⟨y, hy, hyG⟩ := dense_WOf_chain σ hσ (n + 1) (O ∩ WOf σ hσ 0)
        (hO.inter hopenW0) h inter_subset_right
      exact ⟨y, hy.1, Or.inl hyG⟩
    · have hsub : O ⊆ (closure (WOf σ hσ 0))ᶜ := by
        intro x hx
        by_contra hxc
        have hxc' : x ∈ closure (WOf σ hσ 0) := by simpa using hxc
        exact h ((mem_closure_iff.mp hxc') O hO hx)
      obtain ⟨x, hx⟩ := hOne
      exact ⟨x, hx, Or.inr (hsub hx)⟩
  have hdense := dense_iInter_of_isOpen_nat hGopen hGdense
  obtain ⟨x, hxG, hxW0⟩ := hdense.exists_mem_open hopenW0 hneW0
  have hxW : ∀ n, x ∈ WOf σ hσ n := by
    intro n
    rcases n with _ | n
    · exact hxW0
    · rcases Set.mem_iInter.mp hxG n with h | h
      · exact h
      · exact absurd hxW0 (fun h0 => h (subset_closure h0))
  have hchain : ∀ n, ∃! p, p ∈ nodesOf σ hσ n ∧ x ∈ σ p := by
    intro n
    induction n with
    | zero =>
      refine ⟨[], ⟨?_, ?_⟩, ?_⟩
      · rw [mem_nodesOf_zero]
      · obtain ⟨p, hp, hx⟩ := (mem_WOf).mp hxW0
        rw [mem_nodesOf_zero] at hp
        subst hp
        exact hx
      · intro p hpp
        rw [mem_nodesOf_zero] at hpp
        exact hpp.1
    | succ n ih =>
      obtain ⟨q, ⟨hqN, hqx⟩, huniq⟩ := ih
      have hxWn : x ∈ WOf σ hσ (n + 1) := hxW (n + 1)
      obtain ⟨p, hpN, hxp⟩ := (mem_WOf).mp hxWn
      rw [mem_nodesOf_succ] at hpN
      rcases hpN with ⟨q', hq'N, V, hV, rfl⟩
      have hVq : σ (V :: q') ⊆ σ q' :=
        sigma_child_subset σ hσ (legal_nodesOf σ hσ n q' hq'N) hV
      have hxq' : x ∈ σ q' := hVq hxp
      have hqq' : q' = q := huniq q' ⟨hq'N, hxq'⟩
      subst q'
      refine ⟨V :: q, ⟨?_, hxp⟩, ?_⟩
      · rw [mem_nodesOf_succ]; exact ⟨q, hqN, V, hV, rfl⟩
      · intro p' ⟨hp'N, hxp'⟩
        rw [mem_nodesOf_succ] at hp'N
        rcases hp'N with ⟨q'', hq''N, V', hV', rfl⟩
        have hV'q : σ (V' :: q'') ⊆ σ q'' :=
          sigma_child_subset σ hσ (legal_nodesOf σ hσ n q'' hq''N) hV'
        have hxq'' : x ∈ σ q'' := hV'q hxp'
        have hq''q : q'' = q := huniq q'' ⟨hq''N, hxq''⟩
        subst q''
        by_contra hne
        have hdisj := (famOf_spec σ hσ (legal_nodesOf σ hσ n q hqN)).2.1 V hV V' hV' (by
          intro hVV; exact hne (by rw [hVV]))
        rw [disjoint_iff_inter_eq_empty] at hdisj
        exact (Set.mem_empty_iff_false x).mp (hdisj ▸ ⟨hxp, hxp'⟩)
  -- build the play
  choose q hq using fun n => (hchain n).exists
  have hqspec : ∀ n, q n ∈ nodesOf σ hσ n ∧ x ∈ σ (q n) := hq
  have hq0 : q 0 = [] := by
    have h0 : ([] : List (Set X)) ∈ nodesOf σ hσ 0 ∧ x ∈ σ [] := by
      refine ⟨?_, ?_⟩
      · rw [mem_nodesOf_zero]
      · obtain ⟨p, hp, hx⟩ := (mem_WOf).mp hxW0
        rw [mem_nodesOf_zero] at hp
        subst hp
        exact hx
    exact ((hchain 0).unique h0 (hqspec 0)).symm
  have hqstep : ∀ n, ∃ V, q (n + 1) = V :: q n := by
    intro n
    have h1 := hqspec (n + 1)
    rw [mem_nodesOf_succ] at h1
    rcases h1.1 with ⟨q', hq'N, V, hV, hEq⟩
    have hVq : σ (V :: q') ⊆ σ q' :=
      sigma_child_subset σ hσ (legal_nodesOf σ hσ n q' hq'N) hV
    have hxq' : x ∈ σ q' := hVq (hEq ▸ h1.2)
    have huniq : q' = q n := (hchain n).unique ⟨hq'N, hxq'⟩ (hqspec n)
    refine ⟨V, ?_⟩
    rw [← hEq, huniq]
  choose V hV using hqstep
  have hhist : ∀ n, hist V n = q n := by
    intro n
    induction n with
    | zero => show [] = q 0; rw [hq0]
    | succ n ih => show V n :: hist V n = q (n + 1); rw [hV n, ih]
  have hlegal : ∀ n, Legal σ (hist V n) := fun n => by
    rw [hhist n]
    exact legal_nodesOf σ hσ n (q n) (hqspec n).1
  have hinter := hwins V hlegal
  have hxmem : x ∈ ⋂ n, V n := by
    rw [Set.mem_iInter]
    intro n
    have hL : Legal σ (hist V (n + 1)) := hlegal (n + 1)
    have hsub : σ (hist V (n + 1)) ⊆ V n := (hσ _ hL).2.2 (V n) (hist V n) rfl
    exact hsub (by rw [hhist (n + 1)]; exact (hqspec (n + 1)).2)
  rw [hinter] at hxmem
  exact (Set.mem_empty_iff_false x).mp hxmem
