import OMAStatements.S_arxiv_2010_08343

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_08343.main := by
  intro F _ _ k r A
  show Function.Surjective (fromCols (-Aᵀ) (1 : Matrix (Fin r) (Fin r) F)).mulVec ∧
      ∀ c : Fin k ⊕ Fin r → F,
        fromCols (-Aᵀ) (1 : Matrix (Fin r) (Fin r) F) *ᵥ c = 0 ↔
          ∃ x : Fin k → F, x ᵥ* fromCols (1 : Matrix (Fin k) (Fin k) F) A = c
  have Hl : ∀ (j : Fin r) (i : Fin k),
      (fromCols (-Aᵀ) (1 : Matrix (Fin r) (Fin r) F)) j (Sum.inl i) = -A i j := by
    intro j i
    simp [Matrix.fromCols, Matrix.neg_apply, Matrix.transpose_apply]
  have Hr : ∀ (j b : Fin r),
      (fromCols (-Aᵀ) (1 : Matrix (Fin r) (Fin r) F)) j (Sum.inr b) = (if j = b then 1 else 0) := by
    intro j b
    simp [Matrix.fromCols, Matrix.one_apply]
  have Gl : ∀ (i : Fin k) (a : Fin k),
      (fromCols (1 : Matrix (Fin k) (Fin k) F) A) i (Sum.inl a) = (if i = a then 1 else 0) := by
    intro i a
    simp [Matrix.fromCols, Matrix.one_apply]
  have Gr : ∀ (i : Fin k) (b : Fin r),
      (fromCols (1 : Matrix (Fin k) (Fin k) F) A) i (Sum.inr b) = A i b := by
    intro i b
    simp [Matrix.fromCols]
  have key : ∀ (j : Fin r) (c : Fin k ⊕ Fin r → F),
      (fromCols (-Aᵀ) (1 : Matrix (Fin r) (Fin r) F) *ᵥ c) j
        = -(∑ i : Fin k, A i j * c (Sum.inl i)) + c (Sum.inr j) := by
    intro j c
    show ∑ x : Fin k ⊕ Fin r, (fromCols (-Aᵀ) (1 : Matrix (Fin r) (Fin r) F)) j x * c x = _
    rw [Fintype.sum_sum_type]
    simp only [Hl, Hr]
    simp [Finset.sum_ite_eq']
  refine ⟨?_, ?_⟩
  · intro y
    refine ⟨fun x => Sum.elim (fun _ => 0) y x, ?_⟩
    funext j
    rw [key j]
    simp
  · intro c
    constructor
    · intro h
      refine ⟨fun i => c (Sum.inl i), ?_⟩
      funext j
      cases j with
      | inl a =>
        show ∑ i : Fin k, c (Sum.inl i) * (fromCols (1 : Matrix (Fin k) (Fin k) F) A) i (Sum.inl a)
            = c (Sum.inl a)
        simp only [Gl]
        simp [Finset.sum_ite_eq]
      | inr b =>
        show ∑ i : Fin k, c (Sum.inl i) * (fromCols (1 : Matrix (Fin k) (Fin k) F) A) i (Sum.inr b)
            = c (Sum.inr b)
        simp only [Gr]
        have hb : -(∑ i : Fin k, A i b * c (Sum.inl i)) + c (Sum.inr b) = 0 := by
          have h2 := key b c
          rw [h] at h2
          simpa using h2.symm
        rw [show c (Sum.inr b) = ∑ i : Fin k, A i b * c (Sum.inl i) from by linear_combination hb]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · intro ⟨x, hx⟩
      funext j
      rw [key j]
      have hxl : ∀ i : Fin k, c (Sum.inl i) = x i := by
        intro i
        have h1 : ∑ a : Fin k, x a * (fromCols (1 : Matrix (Fin k) (Fin k) F) A) a (Sum.inl i)
            = c (Sum.inl i) := congrFun hx (Sum.inl i)
        simp only [Gl] at h1
        simp [Finset.sum_ite_eq] at h1
        exact h1.symm
      have hxr : ∀ b : Fin r, c (Sum.inr b) = ∑ i : Fin k, x i * A i b := by
        intro b
        have h1 : ∑ a : Fin k, x a * (fromCols (1 : Matrix (Fin k) (Fin k) F) A) a (Sum.inr b)
            = c (Sum.inr b) := congrFun hx (Sum.inr b)
        simp only [Gr] at h1
        exact h1.symm
      simp only [hxl]
      rw [hxr j]
      have hs : (∑ i : Fin k, A i j * x i) = ∑ i : Fin k, x i * A i j :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hs]
      simp
