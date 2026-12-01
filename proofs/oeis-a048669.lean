import OMAStatements.S_oeis_a048669

open OMA.S_oeis_a048669

/-- Among any `n` consecutive integers (with `1 ≤ n`) there is one coprime to `n`:
a complete residue system mod `n` contains a residue coprime to `n`. -/
theorem hasCoprime_self (n : ℕ) (hn : 1 ≤ n) : HasCoprimeInEveryInterval n n := by
  intro i
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  have h1 : 0 ≤ (1 - i) % (n : ℤ) := Int.emod_nonneg _ hn0
  have h2 : (1 - i) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hn)
  refine ⟨((1 - i) % (n : ℤ)).toNat, (Int.toNat_lt h1).mpr h2, ?_⟩
  have hj : (((1 - i) % (n : ℤ)).toNat : ℤ) = (1 - i) % (n : ℤ) := Int.toNat_of_nonneg h1
  rw [hj]
  have hdiv : (n : ℤ) ∣ (i + (1 - i) % (n : ℤ)) - 1 := by
    have h := Int.emod_add_mul_ediv (1 - i) (n : ℤ)
    use -((1 - i) / (n : ℤ))
    linarith [h]
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (Int.natAbs (i + (1 - i) % (n : ℤ))) n with hddef
  have hdl : d ∣ Int.natAbs (i + (1 - i) % (n : ℤ)) := Nat.gcd_dvd_left _ _
  have hdr : d ∣ n := Nat.gcd_dvd_right _ _
  have hd1 : (d : ℤ) ∣ (i + (1 - i) % (n : ℤ)) :=
    (Int.ofNat_dvd.mpr hdl).trans Int.natAbs_dvd_self
  have hd2 : (d : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr hdr
  have htemp := dvd_sub hd1 (hd2.trans hdiv)
  rw [sub_sub_cancel] at htemp
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp htemp)

theorem OMA.solution : type_of% @OMA.S_oeis_a048669.main := by
  classical
  refine ⟨fun n => Nat.find ⟨n.1, hasCoprime_self n.1 n.2⟩, ?_, ?_⟩
  · intro n
    exact ⟨Nat.find_spec ⟨n.1, hasCoprime_self n.1 n.2⟩,
      fun m hm => Nat.find_min ⟨n.1, hasCoprime_self n.1 n.2⟩ hm⟩
  · intro g hg
    funext n
    have hP : HasCoprimeInEveryInterval n.1 (Nat.find ⟨n.1, hasCoprime_self n.1 n.2⟩) :=
      Nat.find_spec _
    rcases Nat.lt_trichotomy (g n) (Nat.find ⟨n.1, hasCoprime_self n.1 n.2⟩) with h | h | h
    · exact absurd (hg n).1 (Nat.find_min ⟨n.1, hasCoprime_self n.1 n.2⟩ h)
    · exact h
    · exact absurd hP ((hg n).2 _ h)
