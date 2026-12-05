import OMAStatements.S_mo_339618

-- Problem mo-339618: for every n ≥ 1 there is an arithmetic progression of odd numbers whose
-- composite terms m all have at least n divisors of φ(m) that do not divide m - 1.
-- Upstream: statements/mo-339618.lean (declaration OMA.S_mo_339618.main)
-- Credit: @marcusbuffett
--
-- Progression (from a comment on the MathOverflow question): m_k = 3^(n+1) (2k + 1). Each term is
-- odd, 3^(n+1) ∣ m gives φ(3^(n+1)) = 2·3^n ∣ φ(m), and m ≡ 0 (mod 3) gives m - 1 ≡ 2 (mod 3), so
-- none of 3, 3^2, ..., 3^n divides m - 1.

theorem OMA.solution : type_of% @OMA.S_mo_339618.main := by
  intro n _
  refine ⟨2 * 3 ^ (n + 1), 3 ^ (n + 1), Nat.one_le_iff_ne_zero.mpr (by positivity), ?_, ?_⟩
  · intro k
    have h3 : Odd (3 ^ (n + 1)) := Odd.pow (by decide)
    have : 2 * 3 ^ (n + 1) * k + 3 ^ (n + 1) = 3 ^ (n + 1) * (2 * k + 1) := by ring
    rw [this]
    exact h3.mul (odd_two_mul_add_one k)
  · intro k hm _
    set m := 2 * 3 ^ (n + 1) * k + 3 ^ (n + 1) with hmdef
    have hm' : m = 3 ^ (n + 1) * (2 * k + 1) := by rw [hmdef]; ring
    have hdvd : 3 ^ (n + 1) ∣ m := ⟨2 * k + 1, hm'⟩
    have htot : 3 ^ n ∣ Nat.totient m := by
      have h1 : Nat.totient (3 ^ (n + 1)) ∣ Nat.totient m := Nat.totient_dvd_of_dvd hdvd
      rw [Nat.totient_prime_pow (by norm_num) (by omega)] at h1
      exact (Dvd.intro _ rfl).trans h1
    have hm0 : m ≠ 0 := by omega
    have hφ0 : Nat.totient m ≠ 0 := by
      rw [Ne, Nat.totient_eq_zero]; exact hm0
    have h3m : 3 ∣ m := (dvd_pow_self 3 (by omega)).trans hdvd
    -- the divisors 3^1, ..., 3^n
    have hsub : (Finset.Icc 1 n).image (fun i => 3 ^ i) ⊆
        (Nat.totient m).divisors.filter (fun d => ¬ d ∣ m - 1) := by
      intro d hd
      simp only [Finset.mem_image, Finset.mem_Icc] at hd
      obtain ⟨i, ⟨hi1, hin⟩, rfl⟩ := hd
      simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨(pow_dvd_pow 3 hin).trans htot, hφ0⟩, ?_⟩
      intro h
      have h3 : 3 ∣ m - 1 := (dvd_pow_self 3 (by omega)).trans h
      have : 3 ∣ m - (m - 1) := Nat.dvd_sub h3m h3
      rw [Nat.sub_sub_self (by omega)] at this
      omega
    calc n = ((Finset.Icc 1 n).image (fun i => 3 ^ i)).card := by
            rw [Finset.card_image_of_injective _ (Nat.pow_right_injective (by norm_num : 2 ≤ 3))]
            simp
      _ ≤ _ := Finset.card_le_card hsub
