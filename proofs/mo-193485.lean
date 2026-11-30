import OMAStatements.S_mo_193485

theorem OMA.solution : type_of% @OMA.S_mo_193485.main := by
  refine ⟨?_, ?_⟩
  · intro c r hr ⟨h0, h1⟩
    have h' : (1 : ℝ) ≤ |1 - c| + |0 - c| := by
      have t := abs_add_le (1 - c) (c - 0)
      simpa using t
    have h3 : (2 : ℝ) * r < 1 := by linarith
    have : (1 : ℝ) < 1 := by linarith [h', h0, h1, h3]
    exact lt_irrefl 1 this
  · intro r hr
    exact ⟨0, 1, by simpa using hr, by simpa using hr⟩
