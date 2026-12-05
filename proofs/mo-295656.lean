import OMAStatements.S_mo_295656

private lemma two_mul_totient_le {n : ℕ} (h2 : 2 ∣ n) : 2 * Nat.totient n ≤ n := by
  rcases h2 with ⟨m, rfl⟩
  have hodd : ∀ a, (2 * m).Coprime a → a % 2 = 1 := fun a ha => by
    by_contra h
    have := Nat.dvd_gcd (dvd_mul_right 2 m) (show 2 ∣ a by omega)
    rw [ha.gcd_eq_one] at this; omega
  have hle := Finset.card_le_card_of_injOn (s := (Finset.range (2 * m)).filter (2 * m).Coprime)
    (t := Finset.range m) (fun x => x / 2)
    (fun a ha => by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha ⊢; omega)
    (fun a ha b hb hab => by
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
      have := hodd a ha.2; have := hodd b hb.2; dsimp at hab; omega)
  rw [Finset.card_range, ← Nat.totient_eq_card_coprime] at hle; omega

private lemma isSquare_of_odd_divisors {n : ℕ} (hn : 0 < n) (hodd : Odd n.divisors.card) :
    IsSquare n := by
  by_contra hnsq
  have hne : ∀ d ∈ n.divisors, d ≠ n / d := fun d hd heq =>
    hnsq ⟨d, by rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd), ← heq]⟩
  have hpart : n.divisors =
      n.divisors.filter (fun d => d < n / d) ∪ n.divisors.filter (fun d => n / d < d) := by
    ext d; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hd => ?_, fun h => h.elim And.left And.left⟩
    have := hne d hd
    by_cases h : d < n / d
    · exact Or.inl ⟨hd, h⟩
    · exact Or.inr ⟨hd, by omega⟩
  have hdisj : Disjoint (n.divisors.filter (fun d => d < n / d))
      (n.divisors.filter (fun d => n / d < d)) := by
    rw [Finset.disjoint_left]; intro d h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  have hcard : (n.divisors.filter (fun d => d < n / d)).card =
      (n.divisors.filter (fun d => n / d < d)).card := by
    refine Finset.card_bij (fun d _ => n / d) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      refine ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hn.ne'⟩, ?_⟩
      rw [Nat.div_div_self hd.1.1 hn.ne']; exact hd.2
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Nat.mem_divisors] at ha hb
      have := congrArg (n / ·) hab
      rwa [Nat.div_div_self ha.1.1 hn.ne', Nat.div_div_self hb.1.1 hn.ne'] at this
    · intro b hb
      simp only [Finset.mem_filter, Nat.mem_divisors] at hb
      refine ⟨n / b, ?_, Nat.div_div_self hb.1.1 hn.ne'⟩
      simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨Nat.div_dvd_of_dvd hb.1.1, hn.ne'⟩, ?_⟩
      rw [Nat.div_div_self hb.1.1 hn.ne']; exact hb.2
  rw [hpart, Finset.card_union_of_disjoint hdisj, hcard] at hodd
  rcases hodd with ⟨r, hr⟩; omega

private lemma coprime_sq {p e m : ℕ} (hcop : (p ^ e).Coprime m) :
    (p ^ (2 * e)).Coprime (m * m) := by
  rw [show p ^ (2 * e) = (p ^ e) ^ 2 by ring, show m * m = m ^ 2 by ring]
  exact (hcop.pow_left 2).pow_right 2

private lemma totient_sq_eq (k : ℕ) : Nat.totient (k * k) = k * Nat.totient k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · simp
    · set n := k + 2
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      let e := n.factorization p
      have he : 0 < e := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
      let m := n / p ^ e
      have hmul : p ^ e * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hcop : (p ^ e).Coprime m :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))).pow_left e
      have hmlt : m < n := by
        have := le_trans hp.two_le (Nat.le_self_pow he.ne' p)
        have : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; omega
        nlinarith
      rw [show n * n = p ^ (2 * e) * (m * m) by rw [← hmul]; ring,
        Nat.totient_mul (coprime_sq hcop), ih m hmlt, ← hmul, Nat.totient_mul hcop,
        Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hp he,
        show p ^ (2 * e - 1) = p ^ e * p ^ (e - 1) by rw [← pow_add]; congr 1; omega]
      ring

private lemma two_mul_add_one_le_pow {p e : ℕ} (hp : 3 ≤ p) (he : 1 ≤ e) :
    2 * e + 1 ≤ p ^ e ∧ (2 * e + 1 = p ^ e → p = 3 ∧ e = 1) := by
  induction e with
  | zero => omega
  | succ e ih =>
    rcases e with _ | e
    · simp; omega
    · obtain ⟨hle, _⟩ := ih (by omega)
      have hpow : p ^ (e + 2) = p * p ^ (e + 1) := by ring
      exact ⟨by nlinarith, fun h => by nlinarith⟩

private lemma card_divisors_sq_le {k : ℕ} (hodd : Odd k) :
    (k * k).divisors.card ≤ k ∧ ((k * k).divisors.card = k → k = 1 ∨ k = 3) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k
    · rcases hodd with ⟨r, hr⟩; omega
    · simp
    · set n := k + 2
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp3 : 3 ≤ p := by
        have h2 : p ≠ 2 := fun h => by
          rcases hodd with ⟨r, hr⟩; rcases (h ▸ Nat.minFac_dvd n : 2 ∣ n) with ⟨s, hs⟩; omega
        have := hp.two_le; omega
      let e := n.factorization p
      have he : 1 ≤ e := hp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
      let m := n / p ^ e
      have hmul : p ^ e * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hcop : (p ^ e).Coprime m :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (by omega))).pow_left e
      have hmpos : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hmul; omega
      have hmodd : Odd m := Nat.odd_iff.mpr (by
        by_contra hm2
        have h2n : 2 ∣ n := hmul ▸ dvd_mul_of_dvd_right (show 2 ∣ m by omega) _
        rcases hodd with ⟨r, hr⟩; rcases h2n with ⟨s, hs⟩; omega)
      have hmlt : m < n := by
        have := le_trans hp3 (Nat.le_self_pow (show e ≠ 0 by omega) p); nlinarith
      obtain ⟨hle_m, heq_m⟩ := ih m hmlt hmodd
      obtain ⟨hle_p, heq_p⟩ := two_mul_add_one_le_pow hp3 he
      have hdiv : (n * n).divisors.card = (2 * e + 1) * (m * m).divisors.card := by
        rw [show n * n = p ^ (2 * e) * (m * m) by rw [← hmul]; ring,
          (coprime_sq hcop).card_divisors_mul, Nat.divisors_prime_pow hp,
          Finset.card_map, Finset.card_range]
      have hpos_m : 0 < (m * m).divisors.card :=
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by positivity)⟩
      refine ⟨by rw [hdiv, ← hmul]; exact Nat.mul_le_mul hle_p hle_m, fun heq => ?_⟩
      rw [hdiv, ← hmul] at heq
      obtain ⟨hp_eq, he_eq⟩ := heq_p (by nlinarith)
      rw [hp_eq, he_eq] at hmul hcop
      rcases heq_m (by nlinarith) with hm1 | hm3
      · right; rw [hm1] at hmul; omega
      · exfalso; rw [hm3] at hcop; norm_num at hcop

theorem OMA.solution : type_of% @OMA.S_mo_295656.main := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, heq⟩
    have hodd : Odd n := Nat.odd_iff.mpr (by
      by_contra h2
      have := two_mul_totient_le (show 2 ∣ n by omega)
      have : 0 < n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
      omega)
    have hodd_d : Odd n.divisors.card := by
      rcases hodd with ⟨r, hr⟩; exact ⟨Nat.totient n - r - 1, by omega⟩
    obtain ⟨k, rfl⟩ := isSquare_of_odd_divisors hn hodd_d
    have hkodd : Odd k := Nat.odd_iff.mpr (by
      by_contra h; rcases hodd with ⟨r, hr⟩
      rcases dvd_mul_of_dvd_left (show 2 ∣ k by omega) k with ⟨t, ht⟩; omega)
    rw [totient_sq_eq] at heq
    have hdvd : k ∣ (k * k).divisors.card := by
      refine ⟨2 * Nat.totient k - k, ?_⟩
      have hle : k ≤ 2 * Nat.totient k := by nlinarith
      zify [hle] at heq ⊢; linarith
    have hle1 : k ≤ (k * k).divisors.card :=
      Nat.le_of_dvd (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩) hdvd
    obtain ⟨hle2, heq2⟩ := card_divisors_sq_le hkodd
    rcases heq2 (le_antisymm hle2 hle1) with rfl | rfl <;> simp
  · rintro (rfl | rfl) <;> decide
