import OMAStatements.S_mo_220040

theorem OMA.solution : type_of% @OMA.S_mo_220040.main := by
  intro f hsurj
  have hle : Module.finrank ℝ (Fin 15 → ℝ) ≤ Module.finrank ℝ (Fin 2 → ℝ) := by
    have htop : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
    have h2 : Module.finrank ℝ (Fin 15 → ℝ) = Module.finrank ℝ (LinearMap.range f) := by
      rw [htop]; exact (finrank_top ℝ (Fin 15 → ℝ)).symm
    rw [h2]; exact LinearMap.finrank_range_le f
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
  norm_num at hle
