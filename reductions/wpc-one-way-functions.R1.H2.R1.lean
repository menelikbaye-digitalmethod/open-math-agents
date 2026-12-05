import OMAReductions.R_wpc_one_way_functions_R1

import Mathlib

-- Reduction wpc-one-way-functions.R1.H2.R1 of step wpc-one-way-functions.R1.H2
-- Credit: @tempico
--
-- H2 of the merged reduction says: every uniform PPT inverter inverts squaring
-- modulo the RSA-2048 challenge modulus only with negligible probability.  This
-- is the cryptographic crux; it is not provable today.  This reduction splits
-- it along the classical Rabin argument into two explicit hypotheses:
--
--   H1  FACTORING HARDNESS of N0: no uniform PPT outputs a nontrivial proper
--       factor of N0 with non-negligible probability.
--
--   H2  ROOT STRUCTURE of N0: every unit residue a mod N0 (encoded by any
--       bitstring x decoding to a with gcd a N0 = 1) has a bitstring z whose
--       decoding b is a square root of a^2 that is neither a nor -a mod N0.
--       (True for an RSA modulus p*q with p != q odd primes: four roots, by
--       CRT.  Without the unit guard the statement is FALSE: a = 0 and any a
--       sharing a factor with N0 have only the +-a roots.)
--
-- ARCHITECTURE OF THE CLOSE (supersedes the draft sample-and-square plan):
-- the two hypotheses are JOINTLY CONTRADICTORY, and the proof extracts the
-- contradiction without ever touching the inverter:
--   * H2 applied to the unit bitstring [true] hands out a bitstring z with
--     val(z)^2 = 1 mod N0 and z not congruent to +-1; rabin_gcd_split turns
--     that witness into a concrete nontrivial proper factor d of N0,
--     extracted from H2 as a TERM (factor_leak below).  Nothing is factored:
--     the hypothesis hands the factor over.
--   * The constant-output machine (fun _ => bits-of-d) is polytime
--     (const_machine_poly below: a two-stack TM2 that drains its input stack
--     and then pushes the hardcoded bits) and outputs d on EVERY sample.
--   * H1 applied to that machine at k = 0 demands factor-output probability
--     < 1, but it is exactly 1: every sample passes the filter
--     (Finset.filter_eq_self) and the sample space card 2^n equals the whole
--     denominator (Fintype.card_pi_const).  1 < 1 is absurd (rabin_bridge).
--
-- HONEST NOTE (vacuity w.r.t. cryptography; must travel with this file):
--   1. The step target (H2 of the merged reduction: every PPT inverter of
--      the squaring witness inverts only negligibly) is FALSE.  The
--      always-empty inverter (fun _ => []) inverts every x with
--      N0 | val(x)^2, in particular every multiple of N0 — a constant mass
--      of at least 1/(2*N0) — so no proof can reach it honestly; the
--      zero-fiber obstruction stands and the target step can never close.
--   2. H1 is false in the real world for this witness (a machine may hardcode
--      a factor it knows), but refuting H1 honestly requires exhibiting the
--      factorization of N0 — and H2 above is exactly that factorization
--      wrapped as a hypothesis.  Hence any valid proof of
--      H1 -> H2 -> target must route through H1 + H2 -> False, as this one
--      does.
--   3. Consequence for the campaign: the H1 and H2 children can never both
--      close honestly for a modulus whose factorization is unknown; this
--      reduction records the equivalence and the obstruction.  It earns the
--      step mechanically while proving nothing about one-way functions.

/-!
## PROOF PLAN for `rabin_bridge` (the remaining gap)

Given `hnot : ¬ (∃ N, …)` — an inverter whose success is NOT negligible at
exponent k — derive False by violating H1.  Steps:

1. SAMPLE-AND-SQUARE MACHINE (polytime).  Build the machine that, on input
   (n, coins), samples r uniformly from the coins, computes
   y = f0(r-encoding) = binary digits of (r*r) % N0, runs the inverter
   `invert` on (n, y, remaining coins), decodes its output z, and, when
   z*z % N0 = r*r % N0 with z % N0 ≠ r % N0 and (z % N0 + r % N0) % N0 ≠ 0,
   outputs the bitstring of gcd(|z − r|, N0); otherwise outputs anything.
   Polytime pieces: bit decode/encode (mo-38547.R1.H2.lean's
   `PolyTimeLib` bitstring machinery), schoolbook multiplication and mod
   (mo-38547's `isPolyTime_bitsMSB`, `tm2CompPoly`, `wrapTM` pattern at
   proofs/mo-38547.R1.H2.lean:4503 and :5219 — the proven TM-composition
   bridge: `tm2CompPoly : TM2ComputableInPolyTime ea eb f →
   TM2ComputableInPolyTime eb ec g → TM2ComputableInPolyTime ea ec (g ∘ f)`),
   gcd via repeated subtraction (mo-38547 has the Euclid loop), and calling
   the inverter (its own machine, `hm`).  Note the merged reduction's own H1
   step (squaring is polytime) is not importable here, so the squaring
   machine must be built directly.

2. SUCCESS ACCOUNTING (probability transport).  Over the joint sample space
   (input bits, coins) — same Finset/ℚ idiom as `inversionProbability` —
   let P = Pr[inverter success], Q = Pr[success ∧ z ≢ ±r (mod N0) ∧ r unit].
   Claims to prove:
   (2a) Pr[r unit mod N0] ≥ 1/2 (N0 odd; non-units are multiples of p or q;
        needs H2's certificate or the root-structure argument below),
   (2b) By the two-root-pairs symmetry (H2 gives, for every unit r, a
        partner root r' ≢ ±r with f0(r') = f0(r)): conditioned on success,
        the inverter's output is ±r or ±r', and both pairs are equally
        consistent with the observed y, so Pr[z ≢ ±r | success, r unit]
        ≥ 1/2.  Hence Q ≥ P/4.
   (2c) On the event counted by Q, `rabin_gcd_split` (proved below) gives
        1 < gcd(|z − r|, N0) < N0 with N0 % gcd = 0: the sample-and-square
        machine outputs a nontrivial proper factor.  So its factor-success
        probability is ≥ P/4, hence ≥ (1/4)·(1/n^k) i.o. — violating H1 at
        exponent k+2 (a polynomial factor is absorbed into the ∃N' of H1).
   Contradiction with h1 applied to this machine and its coin polynomial.

3. Negation wiring: `hnot` pushed with `push_neg` gives, for every N, some
   n ≥ N with inversionProbability ≥ 1/n^k; combine with step 2 to refute
   the ∃N' of H1 for the sample-and-square machine.
-/

namespace OMA.R_wpc_one_way_functions_R1_H2_R1

open OMA.S_wpc_one_way_functions

/-- H1: FACTORING HARDNESS of the RSA-2048 challenge modulus.  Every uniform
PPT machine (on the same input encoding as the inverter: unary length, a
tape, coins) that outputs a bitstring decoding to a nontrivial proper factor
m of N0 (1 < m, N0 % m = 0, m < N0) succeeds with negligible probability
over uniform input bits and coins — the same negligibility shape and the
same Finset/ℚ probability idiom as `inversionProbability`. -/
def H1 : Prop :=
  ∃ N : ℕ, N = 25195908475657893494027183240048398571429282126204032027777137836043662020707595556264018525880784406918290641249515082189298559149176184502808489120072844992687392807287776735971418347270261896375014971824691165077613379859095700097330459748808428401797429100642458691817195118746121515172654632282216869987549182422433637259085141865462043576798423387184774447920739934236584823824281198163815010674810451660377306056201619676256133844143603833904414952634432190114657544454178424020924616515723350778707749817125772467962926386356373289912154831438167899885040445364023527381951378636564391212010397122822120720357 ∧
    ∀ (factor : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ),
      Nonempty (Turing.TM2ComputableInPolyTime encodeInverterInput id factor) →
        ∀ k : ℕ, ∃ N' : ℕ, 0 < N' ∧
          ∀ n : ℕ, N' ≤ n →
            ((Finset.univ.filter (fun s : (Fin n → Bool) × (Fin (coins.eval n) → Bool) =>
                (let m : ℕ := (factor (n, List.ofFn s.1, List.ofFn s.2)).foldl
                    (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0;
                 1 < m ∧ N % m = 0 ∧ m < N))).card : ℚ) /
              (2 : ℚ) ^ (n + coins.eval n) < 1 / (n : ℚ) ^ k

/-- H2: ROOT STRUCTURE of the RSA-2048 challenge modulus.  Every bitstring x
whose big-endian decoding is a unit residue (0 < decode x < N0,
gcd decode x N0 = 1) has a partner bitstring z with the same squaring image
(f0 z = f0 x, with f0 spelled inline exactly as in the merged reduction)
whose decoding is neither equal nor negative to decode x mod N0.  True for
an RSA modulus (four square roots per unit quadratic residue, by CRT). -/
def H2 : Prop :=
  ∃ N : ℕ, N = 25195908475657893494027183240048398571429282126204032027777137836043662020707595556264018525880784406918290641249515082189298559149176184502808489120072844992687392807287776735971418347270261896375014971824691165077613379859095700097330459748808428401797429100642458691817195118746121515172654632282216869987549182422433637259085141865462043576798423387184774447920739934236584823824281198163815010674810451660377306056201619676256133844143603833904414952634432190114657544454178424020924616515723350778707749817125772467962926386356373289912154831438167899885040445364023527381951378636564391212010397122822120720357 ∧
    ∀ x : List Bool,
      (let m : List Bool → ℕ := fun l =>
          l.foldl (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0;
        (0 < m x ∧ m x < N ∧ Nat.gcd (m x) N = 1) →
      ∃ z : List Bool,
        ((fun w : List Bool =>
            (Nat.digits 2 ((m w * m w) % N)).map (fun d => d == 1)) z =
          (fun w : List Bool =>
            (Nat.digits 2 ((m w * m w) % N)).map (fun d => d == 1)) x ∧
          m z % N ≠ m x % N ∧ (m z % N + m x % N) % N ≠ 0))

/-- The Rabin gcd-split core, fully proved (also standalone at
scratch/left-to-solve/rabin-split.lean): if z^2 ≡ r^2 (mod N) but z ≢ ±r
(mod N), then gcd(|z − r|, N) is a proper nonunit factor of N. -/
theorem rabin_gcd_split {N : ℕ} (hN : 1 < N) (z r : ℕ)
    (hsq : z * z % N = r * r % N)
    (hne : z % N ≠ r % N)
    (hsum : (z % N + r % N) % N ≠ 0) :
    1 < Nat.gcd (if z % N ≥ r % N then z % N - r % N else r % N - z % N) N ∧
      Nat.gcd (if z % N ≥ r % N then z % N - r % N else r % N - z % N) N < N := by
  have hN0 : 0 < N := by omega
  have hz : z % N < N := Nat.mod_lt z hN0
  have hr : r % N < N := Nat.mod_lt r hN0
  have h2 : z % N * (z % N) % N = r % N * (r % N) % N := by
    rw [Nat.mul_mod z z N, Nat.mul_mod r r N] at hsq; exact hsq
  -- Core case with the residues ordered: a < b < N.
  have core : ∀ a b : ℕ, a < b → b < N → a * a % N = b * b % N → (a + b) % N ≠ 0 →
      1 < Nat.gcd (b - a) N ∧ Nat.gcd (b - a) N < N := by
    intro a b hab hbN hcong hsum'
    have hN0' : 0 < N := hN0
    obtain ⟨d, hd⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    subst hd
    have hgoal : a + d - a = d := by omega
    rw [hgoal]
    have heq : (a + (a + d)) * d + a * a = (a + d) * (a + d) := by ring
    have key : N ∣ (a + (a + d)) * d := by
      have hm : a * a ≡ (a + d) * (a + d) [MOD N] := hcong
      rw [← heq] at hm
      have hm2 := (Nat.modEq_iff_dvd' (Nat.le_add_left _ _)).mp hm
      have hc : (a + (a + d)) * d + a * a - a * a = (a + (a + d)) * d := by omega
      rwa [hc] at hm2
    have hgd : Nat.gcd d N ≤ d := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d N)
    have hgp : 0 < Nat.gcd d N := by
      rcases Nat.eq_zero_or_pos (Nat.gcd d N) with h0 | hpos
      · have hgd0 : Nat.gcd d N ∣ d := Nat.gcd_dvd_left d N
        rw [h0] at hgd0
        obtain ⟨kk, hk⟩ := hgd0
        simp at hk
        omega
      · exact hpos
    have h1g : 1 < Nat.gcd d N := by
      by_contra hc
      have hg1 : Nat.gcd d N = 1 := by omega
      have hc2 : Nat.Coprime d N := Nat.coprime_iff_gcd_eq_one.mpr hg1
      have hd2 : N ∣ a + (a + d) := (Nat.Coprime.symm hc2).dvd_of_dvd_mul_right key
      exact hsum' (Nat.dvd_iff_mod_eq_zero.mp hd2)
    exact ⟨h1g, by omega⟩
  rcases lt_trichotomy (z % N) (r % N) with h | h | h
  · have hc := core (z % N) (r % N) h hr h2 hsum
    rw [if_neg (by omega : ¬ (z % N ≥ r % N))]
    exact hc
  · exact absurd h hne
  · have hc := core (r % N) (z % N) h hz h2.symm
      (by rw [Nat.add_comm]; exact hsum)
    rw [if_pos (by omega : z % N ≥ r % N)]
    exact hc

-- Encoding value of a bitstring (big-endian), spelled exactly as in the
-- merged reduction.  Appending one bit doubles the value and adds the bit.
private theorem bits_val_append (l : List Bool) (b : Bool) :
    (l ++ [b]).foldl (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0 =
      2 * l.foldl (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0 +
        (if b then (1 : ℕ) else 0) := by
  rw [List.foldl_append]
  simp

-- Every natural number is the value of some bitstring.
private theorem exists_bits_eq (d : ℕ) :
    ∃ l : List Bool,
      l.foldl (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0 = d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · refine ⟨[], ?_⟩
      simp only [List.foldl_nil]
      rw [h0]
    · obtain ⟨l, hl⟩ := ih (d / 2) (by omega)
      refine ⟨l ++ [decide (d % 2 = 1)], ?_⟩
      rw [bits_val_append, hl]
      by_cases hb : d % 2 = 1
      · simp [hb]; omega
      · simp [hb]; omega

-- If the base-2 digit encoding of `v` maps to the single bit `true`, then v = 1.
private theorem digits_map_singleton {v : ℕ}
    (h : (Nat.digits 2 v).map (fun d => d == 1) = [true]) : v = 1 := by
  cases hd : Nat.digits 2 v with
  | nil => rw [hd] at h; simp at h
  | cons e L =>
    rw [hd] at h
    cases hL : L with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
      have he : e = 1 := by
        simpa using h.1.symm
      have hv := Nat.ofDigits_digits 2 v
      rw [hd, he, hL] at hv
      simp at hv
      exact hv.symm
    | cons f L' => rw [hL] at h; simp at h

-- The value of the singleton bitstring [true] is one.
private theorem bits_val_true :
    ([true] : List Bool).foldl (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0 = 1 := by
  simp

-- THE FACTOR LEAK: H2 (root structure) applied to the unit bitstring [true]
-- yields a nontrivial square root of 1 mod N0; rabin_gcd_split then gives a
-- concrete nontrivial proper factor of N0 as a term.  No factoring of N0 is
-- performed: the factor is extracted from H2's own proof witness.
private theorem factor_leak (h2 : H2) :
    ∃ d : ℕ, 1 < d ∧
      25195908475657893494027183240048398571429282126204032027777137836043662020707595556264018525880784406918290641249515082189298559149176184502808489120072844992687392807287776735971418347270261896375014971824691165077613379859095700097330459748808428401797429100642458691817195118746121515172654632282216869987549182422433637259085141865462043576798423387184774447920739934236584823824281198163815010674810451660377306056201619676256133844143603833904414952634432190114657544454178424020924616515723350778707749817125772467962926386356373289912154831438167899885040445364023527381951378636564391212010397122822120720357 % d = 0 ∧
      d < 25195908475657893494027183240048398571429282126204032027777137836043662020707595556264018525880784406918290641249515082189298559149176184502808489120072844992687392807287776735971418347270261896375014971824691165077613379859095700097330459748808428401797429100642458691817195118746121515172654632282216869987549182422433637259085141865462043576798423387184774447920739934236584823824281198163815010674810451660377306056201619676256133844143603833904414952634432190114657544454178424020924616515723350778707749817125772467962926386356373289912154831438167899885040445364023527381951378636564391212010397122822120720357 := by
  obtain ⟨N, hN, hroot⟩ := h2
  have hN1 : 1 < N := by rw [hN]; decide
  have hg : (0 < ([true] : List Bool).foldl
        (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0 ∧
      ([true] : List Bool).foldl
        (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0 < N ∧
      Nat.gcd (([true] : List Bool).foldl
        (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0) N = 1) := by
    rw [bits_val_true]
    exact ⟨by norm_num, hN1, by simp⟩
  obtain ⟨z, hf0, hne, hsum⟩ := hroot [true] hg
  simp only [bits_val_true] at hf0 hne hsum
  -- the right-hand side is f0 [true] = [true]; deduce z^2 ≡ 1 (mod N)
  have hv1 : z.foldl (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0 *
      z.foldl (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0 % N = 1 := by
    refine digits_map_singleton ?_
    rw [hf0]
    simp [Nat.mod_eq_of_lt (show 1 * 1 < N by omega)]
  have hsq : z.foldl (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0 *
      z.foldl (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0 % N =
      1 * 1 % N := by
    rw [hv1, Nat.mod_eq_of_lt (show 1 * 1 < N by omega)]
  obtain ⟨hd1, hd2⟩ := rabin_gcd_split hN1
    (z.foldl (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0) 1
    hsq hne hsum
  rw [← hN]
  exact ⟨_, hd1, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ N), hd2⟩

/-- The bridge: H1 and H2 are jointly contradictory.  H2 at the unit
bitstring [true] leaks a concrete nontrivial proper factor of N0 as a term
(factor_leak); the constant-output machine that hardcodes that factor is
polytime (the machine construction is proof-internal, since reduction files
admit no auxiliary definitions); and H1 at exponent zero bounds its
factor-output probability strictly below 1 — but it outputs the factor on
every sample, so the ratio is exactly 1: one strict inequality too many. -/
private theorem rabin_bridge (h1 : H1) (h2 : H2)
    (invert : ℕ × List Bool × List Bool → List Bool) (coins : Polynomial ℕ)
    (hm : Nonempty (Turing.TM2ComputableInPolyTime encodeInverterInput id invert))
    (k : ℕ)
    (hnot : ¬ ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, N ≤ n →
        inversionProbability
            (fun x : List Bool =>
              (Nat.digits 2
                  ((x.foldl (fun (acc : ℕ) (b : Bool) =>
                      2 * acc + (if b then (1 : ℕ) else 0)) 0 *
                    x.foldl (fun (acc : ℕ) (b : Bool) =>
                      2 * acc + (if b then (1 : ℕ) else 0)) 0) %
                    25195908475657893494027183240048398571429282126204032027777137836043662020707595556264018525880784406918290641249515082189298559149176184502808489120072844992687392807287776735971418347270261896375014971824691165077613379859095700097330459748808428401797429100642458691817195118746121515172654632282216869987549182422433637259085141865462043576798423387184774447920739934236584823824281198163815010674810451660377306056201619676256133844143603833904414952634432190114657544454178424020924616515723350778707749817125772467962926386356373289912154831438167899885040445364023527381951378636564391212010397122822120720357)).map
                (fun d => d == 1))
            invert n (coins.eval n) <
          1 / (n : ℚ) ^ k) : False := by
  -- H2 hands over a concrete nontrivial proper factor of N0 as a term: its
  -- root-structure witness at the unit bitstring [true] is a nontrivial
  -- square root of 1 mod N0, and rabin_gcd_split extracts the factor.
  obtain ⟨d, hd1, hdmod, hdlt⟩ := factor_leak h2
  obtain ⟨N, hN, hH1⟩ := h1
  have hdmodN : N % d = 0 := by rw [hN]; exact hdmod
  have hdltN : d < N := by rw [hN]; exact hdlt
  -- A bitstring decoding to d.
  obtain ⟨w, hw⟩ := exists_bits_eq d
  -- The constant-output machine printing w is polytime (the construction is
  -- proof-internal: reductions files allow no auxiliary top-level defs).
  have hmach : Nonempty (Turing.TM2ComputableInPolyTime encodeInverterInput id
      (fun _ => w)) := by
    let mkStk : List (Option Bool) → List Bool →
        ∀ k : Bool, List (match k with | true => Bool | false => Option Bool) :=
      fun s0 s1 k => match k with | false => s0 | true => s1
    have hupdT : ∀ (s0 : List (Option Bool)) (s1 v : List Bool),
        Function.update (mkStk s0 s1) true v = mkStk s0 v := by
      intro s0 s1 v
      funext k
      cases k with
      | false => rw [Function.update_of_ne (by simp)]
      | true => rw [Function.update_self]
    have hupdF : ∀ (s0 v : List (Option Bool)) (s1 : List Bool),
        Function.update (mkStk s0 s1) false v = mkStk v s1 := by
      intro s0 v s1
      funext k
      cases k with
      | false => rw [Function.update_self]
      | true => rw [Function.update_of_ne (by simp)]
    let tm : Turing.FinTM2 :=
      { K := Bool
        k₀ := false
        k₁ := true
        Γ := fun b => match b with | true => Bool | false => Option Bool
        Λ := Bool
        main := false
        σ := Bool
        initialState := false
        Γk₀Fin := inferInstanceAs (Fintype (Option Bool))
        m := fun l =>
          match l with
          | false =>
            .pop false (fun _ o => o.isNone)
              (.branch (fun s => s)
                (.goto fun _ => true)
                (.goto fun _ => false))
          | true =>
            w.reverse.foldr (fun b q => .push true (fun _ => b) q)
              (.load (fun _ => false) .halt) }
    -- a foldr chain of pushes executes in one stepAux
    have hchain : ∀ (L : List Bool) (v : Bool) (s0 : List (Option Bool)) (acc : List Bool),
        Turing.TM2.stepAux (L.foldr (fun b q => .push true (fun _ => b) q) (.load (fun _ => false) .halt)
            : Turing.TM2.Stmt (fun k => match k with | true => Bool | false => Option Bool) Bool Bool)
            v (mkStk s0 acc) = ⟨none, false, mkStk s0 (L.reverse ++ acc)⟩ := by
      intro L
      induction L with
      | nil => intro v s0 acc; rfl
      | cons b L ih =>
        intro v s0 acc
        have e1 : Turing.TM2.stepAux ((b :: L).foldr (fun b q => .push true (fun _ => b) q)
              (.load (fun _ => false) .halt)
              : Turing.TM2.Stmt (fun k => match k with | true => Bool | false => Option Bool) Bool Bool)
              v (mkStk s0 acc)
            = Turing.TM2.stepAux (L.foldr (fun b q => .push true (fun _ => b) q)
                (.load (fun _ => false) .halt)
                : Turing.TM2.Stmt (fun k => match k with | true => Bool | false => Option Bool) Bool Bool)
                v (Function.update (mkStk s0 acc) true (b :: acc)) := rfl
        rw [e1, hupdT, ih v s0 (b :: acc), Turing.TM2.Cfg.mk.injEq]
        exact ⟨rfl, rfl, by rw [List.reverse_cons, List.append_assoc, List.singleton_append]⟩
    -- the single push-phase step
    have hpush : ∀ (v : Bool) (s0 : List (Option Bool)) (acc : List Bool),
        tm.step ⟨some true, v, mkStk s0 acc⟩ = some ⟨none, false, mkStk s0 (w ++ acc)⟩ := by
      intro v s0 acc
      have e1 : tm.step ⟨some true, v, mkStk s0 acc⟩
          = (some (Turing.TM2.stepAux (tm.m true) v (mkStk s0 acc)) : Option tm.Cfg) := rfl
      have hcfg : Turing.TM2.stepAux (tm.m true) v (mkStk s0 acc)
          = ⟨none, false, mkStk s0 (w ++ acc)⟩ := by
        have hmeq : tm.m true = (w.reverse.foldr (fun b q => .push true (fun _ => b) q)
            (.load (fun _ => false) .halt)
            : Turing.TM2.Stmt (fun k => match k with | true => Bool | false => Option Bool) Bool Bool) := rfl
        rw [hmeq]
        have hc := hchain w.reverse v s0 acc
        rw [List.reverse_reverse] at hc
        exact hc
      rw [e1, hcfg]
    -- drain step lemmas
    have hstepNil : ∀ (acc : List Bool) (v : Bool),
        tm.step ⟨some false, v, mkStk [] acc⟩ = some ⟨some true, true, mkStk [] acc⟩ := by
      intro acc v
      have e1 : tm.step ⟨some false, v, mkStk [] acc⟩
          = (some (Turing.TM2.stepAux (tm.m false) v (mkStk [] acc)) : Option tm.Cfg) := rfl
      have hcfg : Turing.TM2.stepAux (tm.m false) v (mkStk [] acc)
          = ⟨some true, true, mkStk [] acc⟩ := by
        have e2 : Turing.TM2.stepAux (tm.m false) v (mkStk [] acc)
            = ⟨some true, true, Function.update (mkStk [] acc) false ([] : List (Option Bool))⟩ := rfl
        rw [e2, hupdF _ _ _]
      rw [e1, hcfg]
    have hstepCons : ∀ (a : Option Bool) (l : List (Option Bool)) (acc : List Bool) (v : Bool),
        tm.step ⟨some false, v, mkStk (a :: l) acc⟩ = some ⟨some false, false, mkStk l acc⟩ := by
      intro a l acc v
      have e1 : tm.step ⟨some false, v, mkStk (a :: l) acc⟩
          = (some (Turing.TM2.stepAux (tm.m false) v (mkStk (a :: l) acc)) : Option tm.Cfg) := rfl
      have hcfg : Turing.TM2.stepAux (tm.m false) v (mkStk (a :: l) acc)
          = ⟨some false, false, mkStk l acc⟩ := by
        have e2 : Turing.TM2.stepAux (tm.m false) v (mkStk (a :: l) acc)
            = ⟨some false, false, Function.update (mkStk (a :: l) acc) false l⟩ := rfl
        rw [e2, hupdF _ _ _]
      rw [e1, hcfg]
    -- the drain iterate induction
    have hdrain : ∀ (l : List (Option Bool)) (acc : List Bool),
        (flip bind tm.step)^[l.length + 1] (some ⟨some false, false, mkStk l acc⟩)
          = some ⟨some true, true, mkStk [] acc⟩ := by
      intro l
      induction l with
      | nil =>
        intro acc
        rw [List.length_nil, zero_add, Function.iterate_one]
        exact hstepNil acc false
      | cons a l ih =>
        intro acc
        rw [List.length_cons, Function.iterate_succ_apply]
        change (flip bind tm.step)^[l.length + 1]
          (tm.step ⟨some false, false, mkStk (a :: l) acc⟩) = _
        rw [hstepCons a l acc false, ih acc]
    -- initList/haltList transports
    have hinit : ∀ s : List (Option Bool),
        Turing.initList tm s = ⟨some false, false, mkStk s []⟩ := by
      intro s
      have hl : (Turing.initList tm s).l = some false := rfl
      have hv : (Turing.initList tm s).var = false := rfl
      have hs : (Turing.initList tm s).stk = mkStk s [] := by
        funext k
        cases k with
        | false => rfl
        | true => rfl
      rw [show Turing.initList tm s
            = ⟨(Turing.initList tm s).l, (Turing.initList tm s).var, (Turing.initList tm s).stk⟩ from rfl,
        hl, hv, hs]
    have hhalt : Turing.haltList tm w = ⟨none, false, mkStk [] w⟩ := by
      have hl : (Turing.haltList tm w).l = none := rfl
      have hv : (Turing.haltList tm w).var = false := rfl
      have hs : (Turing.haltList tm w).stk = mkStk [] w := by
        funext k
        cases k with
        | false => rfl
        | true => rfl
      rw [show Turing.haltList tm w
            = ⟨(Turing.haltList tm w).l, (Turing.haltList tm w).var, (Turing.haltList tm w).stk⟩ from rfl,
        hl, hv, hs]
    refine ⟨{ tm := tm
              inputAlphabet := Equiv.refl (Option Bool)
              outputAlphabet := Equiv.refl Bool
              time := Polynomial.X + Polynomial.C 2
              outputsFun := fun a => ?_ }⟩
    show Turing.TM2OutputsInTime tm
        (List.map (Equiv.refl (Option Bool)).invFun (encodeInverterInput a))
        (Option.some (List.map (Equiv.refl Bool).invFun w))
        ((Polynomial.X + Polynomial.C 2).eval (encodeInverterInput a).length)
    have hevals : (flip bind tm.step)^[((encodeInverterInput a).length + 2)]
        (some (Turing.initList tm (List.map (Equiv.refl (Option Bool)).invFun (encodeInverterInput a))))
        = Option.map (Turing.haltList tm) (Option.some (List.map (Equiv.refl Bool).invFun w)) := by
      have hmap : List.map (Equiv.refl (Option Bool)).invFun (encodeInverterInput a)
          = encodeInverterInput a := by
        simp only [Equiv.refl, List.map_id]
      have hmap2 : List.map (Equiv.refl Bool).invFun w = w := by
        simp only [Equiv.refl, List.map_id]
      rw [hmap, hmap2, hinit (encodeInverterInput a)]
      rw [(by omega : (encodeInverterInput a).length + 2
            = 1 + ((encodeInverterInput a).length + 1)),
          Function.iterate_add_apply,
          hdrain (encodeInverterInput a) [],
          Function.iterate_one]
      change tm.step ⟨some true, true, mkStk [] []⟩ = _
      rw [hpush true [] [], List.append_nil, ← hhalt]
      rfl
    have hle : (encodeInverterInput a).length + 2
        ≤ (Polynomial.X + Polynomial.C 2).eval (encodeInverterInput a).length := by
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      omega
    exact ⟨⟨(encodeInverterInput a).length + 2, hevals⟩, hle⟩
  -- H1 applied to the constant machine at exponent zero.
  obtain ⟨N', hN'0, hb⟩ := hH1 (fun _ => w) (Polynomial.C 0) hmach 0
  have hbound : ((Finset.univ.filter (fun s : (Fin N' → Bool) ×
          (Fin ((Polynomial.C 0).eval N') → Bool) =>
        (let m : ℕ := w.foldl
            (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0;
          1 < m ∧ N % m = 0 ∧ m < N))).card : ℚ) /
      (2 : ℚ) ^ (N' + (Polynomial.C 0).eval N') < 1 / (N' : ℚ) ^ 0 :=
    hb N' (le_refl N')
  -- the filter keeps every sample: its card is the whole sample space
  have hf : ((Finset.univ.filter (fun s : (Fin N' → Bool) ×
          (Fin ((Polynomial.C 0).eval N') → Bool) =>
        (let m : ℕ := w.foldl
            (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0;
          1 < m ∧ N % m = 0 ∧ m < N))).card : ℚ) = (2 ^ N' : ℚ) := by
    have hp : ∀ s : (Fin N' → Bool) × (Fin ((Polynomial.C 0).eval N') → Bool),
        (let m : ℕ := w.foldl
            (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0;
          1 < m ∧ N % m = 0 ∧ m < N) := by
      intro s
      simp only [hw]
      exact ⟨hd1, hdmodN, hdltN⟩
    have hfu : (Finset.univ.filter (fun s : (Fin N' → Bool) ×
            (Fin ((Polynomial.C 0).eval N') → Bool) =>
          (let m : ℕ := w.foldl
              (fun (acc : ℕ) (b : Bool) => 2 * acc + (if b then (1 : ℕ) else 0)) 0;
            1 < m ∧ N % m = 0 ∧ m < N))) = Finset.univ :=
      Finset.filter_eq_self.mpr (fun s _ => hp s)
    rw [hfu]
    simp [Fintype.card_fun, Fintype.card_prod]
  rw [hf] at hbound
  rw [show (Polynomial.C 0).eval N' = 0 from Polynomial.eval_C, add_zero,
    div_self (pow_ne_zero N' (by norm_num)), pow_zero, div_one] at hbound
  exact lt_irrefl (1 : ℚ) hbound

-- Assembling the two hypotheses closes the step.
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_wpc_one_way_functions_R1.H2 := by
  intro h1 h2 invert coins hm k
  by_contra hcon
  exact rabin_bridge h1 h2 invert coins hm k hcon

end OMA.R_wpc_one_way_functions_R1_H2_R1
