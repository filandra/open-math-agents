import OMAStatements.S_mo_356257

theorem OMA.solution : type_of% @OMA.S_mo_356257.main := by
  intro a b
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨by ring, by ring, ?_⟩
  rw [show (0:ℝ) * 0 - a * b = -(a * b) from by ring, neg_ne_zero, mul_ne_zero_iff]
