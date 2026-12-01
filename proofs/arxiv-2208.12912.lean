import OMAStatements.S_arxiv_2208_12912

open Matrix OMA.S_arxiv_2208_12912

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_12912.main := by
  intro R hR a ha θ v
  have mul_right_transpose : ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (u v w : Fin 3 → ℝ),
      Matrix.of ![u, v, w] * Aᵀ = Matrix.of ![A *ᵥ u, A *ᵥ v, A *ᵥ w] := by
    intro A u v w
    ext i j
    fin_cases i <;>
      simp only [Fin.isValue, Fin.reduceFinMk, Nat.reduceAdd, Matrix.mul_apply, Matrix.of_apply,
        Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] <;>
      ring
  have hmem := (Matrix.mem_specialOrthogonalGroup_iff).mp hR
  have hRRt : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hmem.1
  have hdet : R.det = 1 := hmem.2
  have e1 : ∀ w : Fin 3 → ℝ, R *ᵥ (Rᵀ *ᵥ w) = w := by
    intro w
    rw [Matrix.mulVec_mulVec, hRRt, Matrix.one_mulVec]
  -- key cross product identity: R preserves the cross product (det R = 1, R orthogonal)
  have cross_key : ∀ x y : Fin 3 → ℝ, (R *ᵥ x) ⨯₃ (R *ᵥ y) = R *ᵥ (x ⨯₃ y) := by
    intro x y
    have hdot : ∀ z : Fin 3 → ℝ, z ⬝ᵥ ((R *ᵥ x) ⨯₃ (R *ᵥ y)) = z ⬝ᵥ (R *ᵥ (x ⨯₃ y)) := by
      intro z
      have hv : z ᵥ* R = Rᵀ *ᵥ z := by simpa using Matrix.vecMul_transpose Rᵀ z
      rw [triple_product_eq_det, Matrix.dotProduct_mulVec, hv, triple_product_eq_det]
      show Matrix.det (Matrix.of ![z, R *ᵥ x, R *ᵥ y]) = Matrix.det (Matrix.of ![Rᵀ *ᵥ z, x, y])
      have hM : Matrix.of ![Rᵀ *ᵥ z, x, y] * Rᵀ = Matrix.of ![z, R *ᵥ x, R *ᵥ y] := by
        rw [mul_right_transpose, e1 z]
      rw [← hM, Matrix.det_mul, Matrix.det_transpose, hdet, mul_one]
    funext i
    have h := hdot (Pi.single i 1)
    rw [single_one_dotProduct, single_one_dotProduct] at h
    exact h
  have e2 : R *ᵥ (a ⨯₃ (Rᵀ *ᵥ v)) = (R *ᵥ a) ⨯₃ v := by rw [← cross_key, e1]
  have e3 : a ⬝ᵥ (Rᵀ *ᵥ v) = (R *ᵥ a) ⬝ᵥ v := by
    rw [Matrix.dotProduct_transpose_mulVec]
    exact dotProduct_comm _ _
  simp only [rotate, Matrix.mulVec_add, Matrix.mulVec_smul, e1 v, e2, e3]
