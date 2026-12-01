import OMAStatements.S_mo_172837
theorem OMA.solution : type_of% @OMA.S_mo_172837.main := by
  intro a b d₁ d₂ d₃
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply]
  simp [OMA.S_mo_172837.perturbedPath]
  ring
