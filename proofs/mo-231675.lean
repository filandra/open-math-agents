import OMAStatements.S_mo_231675

theorem OMA.solution : type_of% @OMA.S_mo_231675.main := by
  intro d t hd
  have hd' : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  refine ⟨fun x => ?_, ?_⟩
  · rw [div_le_iff₀ hd', ← Nat.cast_mul, Nat.cast_le, mul_comm t d]
  · rw [Nat.card_Icc]; omega
