import OMAStatements.S_mo_321862

theorem OMA.solution : type_of% @OMA.S_mo_321862.main := by
  have h1 : ∀ n ∈ Finset.Icc 1 40, Nat.Prime (n ^ 2 - n + 41) := by
    set_option maxRecDepth 100000 in decide
  have h2 : ∀ a ∈ Finset.Icc 1 40, ∀ b ∈ Finset.Icc 1 40,
      a ^ 2 - a + 41 = b ^ 2 - b + 41 → a = b := by
    set_option maxRecDepth 100000 in decide
  refine ⟨h1, ?_⟩
  intro a ha b hb hab
  rw [← Finset.coe_Icc] at ha hb
  exact h2 a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hab
