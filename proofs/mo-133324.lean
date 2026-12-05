import OMAStatements.S_mo_133324

open OMA.S_mo_133324

theorem closePrimes (K : ℕ) (hK : 0 < K) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ K * (q - p) ≤ p := by
  by_contra! h
  let p := Nat.nth Nat.Prime
  have hp (n : ℕ) : (p n).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  let R : ℝ := (K : ℝ) / ((K : ℝ) + 1)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR1 : R < 1 := by dsimp [R]; rw [div_lt_one (by positivity)]; linarith
  have hstep (n : ℕ) : (1 : ℝ) / p (n + 1) ≤ R * (1 / p n) := by
    have hlt := hmono (Nat.lt_succ_self n)
    have hg := h (p n) (p (n + 1)) (hp n) (hp (n + 1)) hlt
    have hsum : p n + K * (p n) ≤ K * (p (n + 1)) := by
      rw [Nat.mul_sub_left_distrib] at hg
      omega
    have h0 (n : ℕ) : (0 : ℝ) < p n := by exact_mod_cast (hp n).pos
    have hreal : (p n : ℝ) + K * (p n : ℝ) ≤ K * (p (n + 1) : ℝ) := by
      exact_mod_cast hsum
    dsimp [R]
    rw [div_mul_div_comm, div_le_div_iff₀ (h0 _) (mul_pos (by positivity) (h0 _))]
    nlinarith only [hreal]
  have hb (n : ℕ) : (1 : ℝ) / p n ≤ (1 / (p 0 : ℝ)) * R ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        (1 : ℝ) / p (n + 1) ≤ R * (1 / p n) := hstep n
        _ ≤ R * ((1 / (p 0 : ℝ)) * R ^ n) := mul_le_mul_of_nonneg_left ih hR
        _ = (1 / (p 0 : ℝ)) * R ^ (n + 1) := by rw [pow_succ]; ring
  have hs := ((summable_geometric_of_lt_one hR hR1).mul_left (1 / (p 0 : ℝ))).of_nonneg_of_le
    (fun n => show 0 ≤ (1 : ℝ) / p n by positivity) hb
  let e : ℕ ≃ Nat.Primes := Equiv.ofBijective (fun n => ⟨p n, hp n⟩)
    ⟨fun a b hab => hmono.injective (congrArg Subtype.val hab), by
      intro q
      have hq : q.val ∈ Set.range p := by
        rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
        exact q.property
      obtain ⟨n, hn⟩ := hq
      exact ⟨n, Subtype.ext hn⟩⟩
  exact Nat.Primes.not_summable_one_div (e.summable_iff.mp hs)

theorem OMA.solution : type_of% @OMA.S_mo_133324.main := by
  intro C
  let M := 2 * C + 2
  have hM : 0 < M := by dsimp [M]; omega
  obtain ⟨p, q, hp, hq, hpq, hgap⟩ := closePrimes (16 * M) (by positivity)
  let d := q - p
  have hd : 0 < d := by omega
  have hqd : p + d = q := by omega
  have hsmall : 16 * (M * d) ≤ p := by simpa [d, Nat.mul_assoc] using hgap
  have hlarge : M ≤ p := by nlinarith [Nat.mul_le_mul_left M (show 1 ≤ d by omega)]
  have hqp : q ≤ 2 * p := by
    have hle : d ≤ M * d := by nlinarith
    omega
  let N := M * p
  have hN : 0 < N := Nat.mul_pos hM hp.pos
  refine ⟨p, q, N, hp, hq, hpq, hN, ?_, ?_, ?_⟩
  · dsimp [N, M]
    calc
      C * q ≤ C * (2 * p) := Nat.mul_le_mul_left _ hqp
      _ ≤ (2 * C + 2) * p := by nlinarith
  · dsimp [N]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right p (show M ≤ q by omega)
  have hglobal : (halfResidues p q (p * q)).card ≤ (p / 2) * (q / 2) := by
    have hc : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
    let S := (Finset.range (p / 2)) ×ˢ (Finset.range (q / 2))
    have hS : S.card = (p / 2) * (q / 2) := by simp [S]
    rw [← hS]
    apply Finset.card_le_card_of_injOn (fun n => (n % p, n % q))
    · intro n hn
      simpa [S, halfResidues] using (Finset.mem_filter.mp (show _ ∈ halfResidues p q (p*q) from hn)).2
    · intro a ha b hb hab
      have hm : a ≡ b [MOD p * q] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨congrArg Prod.fst hab, congrArg Prod.snd hab⟩
      have hlt (x : ℕ) (hx : x ∈ halfResidues p q (p*q)) : x < p*q :=
        Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (hlt a ha), Nat.mod_eq_of_lt (hlt b hb)] using hm
  have hlocal : M * (p / 2 - M * d) ≤ (halfResidues p q N).card := by
    let S := (Finset.range M) ×ˢ Finset.Ico (M*d) (p/2)
    have hS : S.card = M * (p/2 - M*d) := by simp [S, Nat.card_Ico]
    have hcoord (x : ℕ × ℕ) (hx : x ∈ S) :
        x.1 < M ∧ M*d ≤ x.2 ∧ x.2 < p/2 := by simpa [S] using hx
    have hpmod (a r : ℕ) (hr : r < p) : (a*p+r) % p = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    rw [← hS]
    apply Finset.card_le_card_of_injOn (fun z : ℕ × ℕ => z.1 * p + z.2)
    · rintro ⟨a,r⟩ h
      obtain ⟨ha, hr, hr'⟩ := hcoord _ h
      change a * p + r ∈ halfResidues p q N
      have hap : a*d ≤ r := (Nat.mul_le_mul_right d ha.le).trans hr
      have heq : a*p+r = a*q+(r-a*d) := by
        rw [← hqd, Nat.mul_add, Nat.add_assoc, Nat.add_sub_of_le hap]
      have hqmod : (a*p+r) % q = r-a*d := by
        rw [heq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hn : a*p+r < N := by
        dsimp [N]
        have hle := Nat.mul_le_mul_right p (show a+1 ≤ M by omega)
        rw [Nat.add_mul] at hle
        omega
      have hqr : r-a*d < q/2 := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, by
        rw [hpmod a r (by omega), hqmod]
        exact ⟨hr', hqr⟩⟩
    · rintro ⟨a,r⟩ ha ⟨b,s⟩ hb hab
      have hr : r < p := by have := (hcoord _ ha).2.2; omega
      have hs : s < p := by have := (hcoord _ hb).2.2; omega
      change a*p+r = b*p+s at hab
      have h := congrArg (fun n => n % p) hab
      rw [hpmod a r hr, hpmod b s hs] at h
      subst s
      have hab' : a*p = b*p := by omega
      have := (Nat.mul_right_cancel_iff hp.pos).mp hab'
      subst b
      rfl
  have hp16 : 16 ≤ p := by nlinarith [Nat.mul_pos hM hd]
  have hl : 3 * p ≤ 8 * (p / 2 - M*d) := by omega
  have hl' : 3 * N ≤ 8 * (halfResidues p q N).card := by
    have h₁ := Nat.mul_le_mul_left M hl
    dsimp [N]
    nlinarith
  have hg' : 4 * (halfResidues p q (p*q)).card ≤ p*q := by
    have h₁ : 2 * (p/2) ≤ p := by omega
    have h₂ : 2 * (q/2) ≤ q := by omega
    have h₃ := Nat.mul_le_mul h₁ h₂
    nlinarith
  have h₁ : (3 : ℚ)/8 ≤ (halfResidues p q N).card / (N : ℚ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    exact_mod_cast (by simpa [Nat.mul_comm] using hl' : 3 * N ≤ (halfResidues p q N).card * 8)
  have h₂ : (halfResidues p q (p*q)).card / ((p : ℚ) * q) ≤ (1 : ℚ)/4 := by
    rw [div_le_div_iff₀ (mul_pos (by exact_mod_cast hp.pos) (by exact_mod_cast hq.pos)) (by norm_num)]
    have hcast : (4 : ℚ) * (halfResidues p q (p*q)).card ≤ (p : ℚ) * q := by
      exact_mod_cast hg'
    linarith
  linarith
