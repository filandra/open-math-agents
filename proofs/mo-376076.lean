import OMAStatements.S_mo_376076

theorem OMA.solution : type_of% @OMA.S_mo_376076.main := by
  intro c hc
  refine ⟨-c, by linarith, fun _ => 1, fun _ => 0, rfl, fun x => ⟨?_, ?_⟩, rfl, rfl⟩
  · exact hasDerivAt_const x (1 : ℝ)
  · show HasDerivAt (fun _ => (0 : ℝ)) (-(-c) * 1 - c * 1) x
    have hz : (-(-c : ℝ) * 1 - c * 1) = 0 := by ring
    rw [hz]
    exact hasDerivAt_const x (0 : ℝ)
