import OMAStatements.S_mo_188699

theorem OMA.solution : type_of% @OMA.S_mo_188699.main := by
  intro G _ f hsurj
  have hcomm : ∀ x y : Equiv.Perm (Fin 3), x * y = y * x := by
    intro x y
    obtain ⟨a, ha⟩ := hsurj x
    obtain ⟨b, hb⟩ := hsurj y
    rw [← ha, ← hb, ← map_mul, ← map_mul, mul_comm]
  have hne : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) ≠
      (Equiv.swap 1 2 * Equiv.swap 0 1) := by
    decide
  exact hne (hcomm _ _)
