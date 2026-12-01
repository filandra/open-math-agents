import OMAStatements.S_mo_77782

open OMA.S_mo_77782

theorem OMA.solution : type_of% @OMA.S_mo_77782.main := by
  classical
  intro k A _ _ _ _
  haveI : IsArtinianRing A := IsArtinianRing.of_finite k A
  obtain ⟨m, hm⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  rw [Ideal.jacobson_bot, Ideal.zero_eq_bot] at hm
  have hex : ∃ m, (Ring.jacobson A) ^ m = ⊥ := ⟨m, hm⟩
  set n := Nat.find hex with hn_def
  have hn : (Ring.jacobson A) ^ n = ⊥ := Nat.find_spec hex
  have hmin : ∀ i < n, (Ring.jacobson A) ^ i ≠ ⊥ := fun i hi ↦ Nat.find_min hex hi
  refine ⟨n, fun i ↦ (Ring.jacobson A) ^ i, fun _ ↦ inferInstance, ?_, hn, ?_⟩
  · show (Ring.jacobson A) ^ 0 = ⊤
    rw [Submodule.pow_zero, Ideal.one_eq_top]
  · intro i hi
    dsimp only
    have hle : (Ring.jacobson A) ^ (i + 1) ≤ (Ring.jacobson A) ^ i :=
      Ideal.pow_le_pow_right (Nat.le_succ i)
    refine ⟨lt_of_le_of_ne hle ?_, ?_⟩
    · intro heq
      have hkey : ∀ k : ℕ, (Ring.jacobson A) ^ (i + k) = (Ring.jacobson A) ^ i := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.add_succ, Submodule.pow_succ, ih, ← Submodule.pow_succ, heq]
      have h1 := hkey (n - i)
      rw [Nat.add_sub_cancel' (Nat.le_of_lt hi)] at h1
      exact hmin i hi (h1.symm.trans hn)
    · by_cases hi0 : i = 0
      · subst hi0
        simp only [Submodule.pow_zero, Ideal.one_eq_top, Nat.zero_add, Submodule.pow_one]
        unfold Layer
        left
        rw [Ideal.map_top]
        unfold Heredity
        refine ⟨?_, ?_, ?_, ?_⟩
        · infer_instance
        · simp
        · have hfree : Module.Free (A ⧸ Ring.jacobson A)
              (⊤ : Submodule (A ⧸ Ring.jacobson A) (A ⧸ Ring.jacobson A)) :=
            Module.Free.of_equiv Submodule.topEquiv.symm
          exact inferInstance
        · rw [Ring.jacobson_quotient_jacobson]
          simp
      · unfold Layer
        right
        rw [← Ideal.IsTwoSided.pow_add]
        exact Ideal.pow_le_pow_right (by omega)
