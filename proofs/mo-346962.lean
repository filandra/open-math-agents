import OMAStatements.S_mo_346962

open Matrix OMA.S_mo_346962

theorem OMA.solution : type_of% @OMA.S_mo_346962.main := by
  intro P Q S hPQ hQP hS hST
  have htrT : trace (T : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, T]
  have hdetT : (T : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [Matrix.det_fin_two]
    simp [T]
  have htrS : trace S = 0 := by
    rw [hST, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hPQ, Matrix.one_mul, htrT]
  have hdetS : S.det = 1 := by
    rw [hST, Matrix.det_mul, Matrix.det_mul, hdetT, mul_one, ← Matrix.det_mul, hQP,
      Matrix.det_one]
  have h01 : S 1 0 = S 0 1 := by
    have h := congrFun (congrFun hS 0) 1
    rw [Matrix.transpose_apply] at h
    exact h
  have htr2 : S 0 0 + S 1 1 = 0 := by
    have h := htrS
    simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at h
    exact h
  have hdet2 : S 0 0 * S 1 1 - S 0 1 * S 1 0 = 1 := by
    rw [Matrix.det_fin_two] at hdetS
    exact hdetS
  rw [h01] at hdet2
  have hc : S 1 1 = -S 0 0 := by linarith
  rw [hc] at hdet2
  nlinarith [sq_nonneg (S 0 0), sq_nonneg (S 0 1)]
