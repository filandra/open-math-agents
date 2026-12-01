import OMAStatements.S_mo_36738

theorem OMA.solution : type_of% @OMA.S_mo_36738.main := by
  intro n hn
  have hne1 : n ≠ 1 := by omega
  have hfac : n.minFac.Prime := Nat.minFac_prime hne1
  have hmf2 : n.minFac ≠ 1 := by
    have := hfac.two_le; omega
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hsplit : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hdvd
  constructor
  · intro h
    rcases h with hp | ⟨a, b, ha, hb, hab⟩
    · left
      rw [hp.minFac_eq]
      exact Nat.div_self (by omega)
    · right
      have ha0 : 0 < a := ha.pos
      have hb0 : 0 < b := hb.pos
      have hmdvd : n.minFac ∣ a * b := by rw [← hab]; exact hdvd
      rcases hfac.dvd_mul.mp hmdvd with h | h
      · have heq : n.minFac = a := ((Nat.Prime.dvd_iff_eq ha hmf2).mp h).symm
        rw [heq, hab]
        rw [Nat.mul_div_cancel_left b ha0]
        exact hb
      · have heq : n.minFac = b := ((Nat.Prime.dvd_iff_eq hb hmf2).mp h).symm
        rw [heq, hab, mul_comm a b]
        rw [Nat.mul_div_cancel_left a hb0]
        exact ha
  · intro h
    rcases h with h1 | hq
    · left
      have : n = n.minFac := by
        have := hsplit
        rw [h1, mul_one] at this
        exact this.symm
      rw [this]
      exact hfac
    · right
      exact ⟨n.minFac, n / n.minFac, hfac, hq, hsplit.symm⟩
