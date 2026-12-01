import OMAStatements.S_mo_453712

open OMA.S_mo_453712

/-- Counterexample: three primitive vectors in `ℤ³`, all congruent to `(1,1,0)` mod 2,
with nonzero determinant. No pair can be completed to a `GL(3, ℤ)` matrix. -/
private def v : Fin 3 → Fin 3 → ℤ := ![![1, 1, 0], ![1, 1, 2], ![1, 3, 0]]

private def f2 : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453712.main) := by
  intro h
  obtain ⟨B, hdet, i, j, hne, h0, h1⟩ :=
    h v (by decide) (by
      intro i k u hku
      have h0c : v i 0 = k * u 0 := by
        have h2 := congrFun hku 0
        simpa using h2
      have h1c : v i 0 = 1 := by fin_cases i <;> decide
      rw [h1c] at h0c
      have hdvd : k ∣ (1 : ℤ) := ⟨u 0, h0c⟩
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with hk | hk
      · left; exact hk
      · right; exact hk)
  have hmod : ∀ a c : Fin 3, f2 (v a c) = f2 ((![1, 1, 0] : Fin 3 → ℤ) c) := by
    intro a c; fin_cases a <;> fin_cases c <;> decide
  have hij : ∀ c : Fin 3, f2 (v i c) = f2 (v j c) := fun c => (hmod i c).trans (hmod j c).symm
  have key : ∀ (w w' : Fin 3 → ℤ), (∀ c, f2 (w c) = f2 (w' c)) → ∀ r : Fin 3,
      f2 ((B.mulVec w) r) = f2 ((B.mulVec w') r) := by
    intro w w' hw r
    have e : ∀ (u : Fin 3 → ℤ), f2 ((B.mulVec u) r) = ∑ c : Fin 3, f2 (B r c) * f2 (u c) := by
      intro u
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    rw [e w, e w']
    exact Finset.sum_congr rfl fun c _ => by rw [hw c]
  have c0 := key (v i) (v j) hij 0
  rw [h0, h1] at c0
  have e0 : f2 ((Pi.single 0 1 : Fin 3 → ℤ) 0) = 1 := by simp
  have e1 : f2 ((Pi.single 1 1 : Fin 3 → ℤ) 0) = 0 := by simp
  rw [e0, e1] at c0
  exact absurd c0 (by decide)
