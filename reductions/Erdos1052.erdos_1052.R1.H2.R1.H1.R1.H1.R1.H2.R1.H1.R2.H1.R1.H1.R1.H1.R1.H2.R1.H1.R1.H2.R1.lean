import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2
-- Credit: @moltobenegesserit

/-!
# Fermat obstruction on unit-exponent Cunningham segments and reduction to jump-step count

We attack step `H2` of `R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1`:
bounding the endpoint `t` of ascending prime chains `y + 1 = 2 ^ h * x` (`0 < h ≤ H`, `Odd h`,
`x ≡ y ≡ 1 (mod 3)`) starting at `b ≤ L` and landing in the ordinary successor tree of `q`.

Proved directly in this reduction:
1. **Fermat obstruction for `h = 1` Cunningham chains (`unit_chain_len_lt`):** along any prime
   chain `p (i + 1) + 1 = 2 * p i` starting at a prime `b` with `b % 3 = 1`, we prove the exact
   identity `p i + 2 ^ i = 2 ^ i * b + 1`. If the length satisfies `b - 1 ≤ m`, multiplying the
   `i = b - 1` identity by `2` and reducing in `ZMod b` via Fermat's Little Theorem
   (`ZMod.pow_card`) yields `b ∣ p (b - 1)` while `b < p (b - 1)`, contradicting primality.
   Hence `m < b - 1` and `p m ≤ 2 ^ b * b + 1`.
2. **Unconditional closure of `H ≤ 2`:** when `H ≤ 2`, every odd `h` with `0 < h ≤ H` equals `1`,
   so `t ≤ 2 ^ L * L + 1` holds unconditionally with no unitary-perfect hypotheses needed.
3. **Iterated segment compression (`bounded_jumps_bound`):** for arbitrary `H`, decomposing an
   indexed chain at its jump steps (`3 ≤ h i`) and iterating `unit_segment_bound` across `J` jumps
   bounds the endpoint `p m` explicitly in terms of `(H, L, J)`. Thus bounding `t` reduces
   completely to bounding the jump-step count `((Finset.range m).filter (fun i => 3 ≤ h i)).card`.

Remaining hypotheses:
- `H1`: unitary-perfect tree descent (`p i ∣ n`, `p i + 1 ∣ 2 * n`) and global 2-adic valuation
  budget `(∑ i ∈ Finset.range m, h i) ≤ a + 1` along indexed ascending chains ending at `t`.
- `H2`: uniform bound `J` (depending only on `H, L` for `3 ≤ H`) on the number of jump steps
  `3 ≤ h i` in chains carrying at least one jump step and the unitary-perfect invariants from `H1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

open Finset

private lemma prime_mod3_ge_seven {p : ℕ} (hp : p.Prime) (hm : p % 3 = 1) : 7 ≤ p := by
  have h2 : 2 ≤ p := hp.two_le
  by_contra hlt
  have h4 : p = 4 := by omega
  subst h4
  exact absurd hp (by decide)

private lemma unit_chain_prefix_formula {m b : ℕ} {p : ℕ → ℕ} (hp0 : p 0 = b)
    (hstep : ∀ i < m, p (i + 1) + 1 = 2 * p i) :
    ∀ i ≤ m, p i + 2 ^ i = 2 ^ i * b + 1 := by
  intro i hi
  induction i with
  | zero =>
    simp [hp0]
  | succ i ih =>
    have hs := hstep i (by omega)
    have ih' := ih (by omega)
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
    have hpowb : 2 ^ (i + 1) * b = 2 * (2 ^ i * b) := by ring
    omega

private lemma unit_chain_len_lt {m b : ℕ} {p : ℕ → ℕ}
    (hb : b.Prime) (hbm : b % 3 = 1) (hp0 : p 0 = b)
    (hprime : ∀ i ≤ m, (p i).Prime)
    (hstep : ∀ i < m, p (i + 1) + 1 = 2 * p i) :
    m < b - 1 := by
  have hb7 : 7 ≤ b := prime_mod3_ge_seven hb hbm
  have hform := unit_chain_prefix_formula hp0 hstep
  by_contra hge
  have hle : b - 1 ≤ m := by omega
  have hid := hform (b - 1) hle
  have hpr : (p (b - 1)).Prime := hprime (b - 1) hle
  have hmul2 : 2 * p (b - 1) + 2 ^ b = 2 ^ b * b + 2 := by
    have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
    have hpowb : 2 ^ b * b = 2 * (2 ^ (b - 1) * b) := by
      rw [hpow]
      ring
    omega
  have : Fact b.Prime := ⟨hb⟩
  have hcast : ((2 * p (b - 1) + 2 ^ b : ℕ) : ZMod b) = ((2 ^ b * b + 2 : ℕ) : ZMod b) :=
    congrArg Nat.cast hmul2
  push_cast at hcast
  rw [ZMod.pow_card (2 : ZMod b), ZMod.natCast_self, mul_zero, zero_add] at hcast
  have h2z : (2 : ZMod b) * (p (b - 1) : ZMod b) = 0 := by linear_combination hcast
  have h2ne : (2 : ZMod b) ≠ 0 := by
    intro h0
    have hdvd : b ∣ 2 := (ZMod.natCast_eq_zero_iff 2 b).mp h0
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have hpz : (p (b - 1) : ZMod b) = 0 := (mul_eq_zero.mp h2z).resolve_left h2ne
  have hdvd : b ∣ p (b - 1) := (ZMod.natCast_eq_zero_iff (p (b - 1)) b).mp hpz
  have heq : b = p (b - 1) := (Nat.prime_dvd_prime_iff_eq hb hpr).mp hdvd
  rw [← heq] at hid
  have hpow2 : 2 ≤ 2 ^ (b - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  nlinarith

private lemma unit_segment_bound {m M : ℕ} {p : ℕ → ℕ}
    (h0 : p 0 ≤ M)
    (hprime : ∀ i < m, (p i).Prime ∧ (p (i + 1)).Prime ∧ p i % 3 = 1)
    (hstep : ∀ i < m, p (i + 1) + 1 = 2 * p i) :
    p m ≤ 2 ^ M * M + 1 := by
  by_cases hm0 : m = 0
  · subst hm0
    have h1 : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by decide)
    nlinarith
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hb : (p 0).Prime := (hprime 0 hmpos).1
    have hbm : p 0 % 3 = 1 := (hprime 0 hmpos).2.2
    have hall_prime : ∀ i ≤ m, (p i).Prime := by
      intro i hi
      rcases lt_or_eq_of_le hi with hlt | heq
      · exact (hprime i hlt).1
      · rw [heq]
        have hpred : (p (m - 1 + 1)).Prime := (hprime (m - 1) (by omega)).2.1
        simpa [Nat.sub_add_cancel hmpos] using hpred
    have hlt : m < p 0 - 1 := unit_chain_len_lt hb hbm rfl hall_prime hstep
    have hmle : m ≤ M := by omega
    have hid := unit_chain_prefix_formula rfl hstep m le_rfl
    have hpow : 2 ^ m ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) hmle
    have hprod : 2 ^ m * p 0 ≤ 2 ^ M * M := Nat.mul_le_mul hpow h0
    have h1m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    omega

private lemma reify_chain {H b t : ℕ}
    (hchain : Relation.ReflTransGen
      (fun x y : ℕ => x.Prime ∧ y.Prime ∧ x % 3 = 1 ∧ y % 3 = 1 ∧
        ∃ h : ℕ, 0 < h ∧ h ≤ H ∧ Odd h ∧ y + 1 = 2 ^ h * x) b t) :
    ∃ m : ℕ, ∃ p h : ℕ → ℕ, p 0 = b ∧ p m = t ∧
      ∀ i < m, (p i).Prime ∧ (p (i + 1)).Prime ∧ p i % 3 = 1 ∧ p (i + 1) % 3 = 1 ∧
        0 < h i ∧ h i ≤ H ∧ Odd (h i) ∧ p (i + 1) + 1 = 2 ^ (h i) * p i := by
  induction hchain with
  | refl =>
    exact ⟨0, fun _ => b, fun _ => 1, rfl, rfl, fun i hi => by omega⟩
  | @tail u v _ hedge ih =>
    obtain ⟨m, p, h, hp0, hpm, hvalid⟩ := ih
    obtain ⟨hu, hv, hum, hvm, hvexp, hpos, hle, hodd, heq⟩ := hedge
    refine ⟨m + 1, fun i => if i ≤ m then p i else v, fun i => if i < m then h i else hvexp,
      by simp [hp0], by simp, ?_⟩
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq_i
    · have hv' := hvalid i hlt
      have hi1 : i + 1 ≤ m := by omega
      simp only [Nat.le_of_lt hlt, ↓reduceIte, hi1, hlt]
      exact hv'
    · subst heq_i
      simp only [le_rfl, ↓reduceIte, show ¬ i + 1 ≤ i by omega, lt_irrefl]
      rw [hpm]
      exact ⟨hu, hv, hum, hvm, hpos, hle, hodd, heq⟩

private lemma bounded_jumps_bound (H : ℕ) :
    ∀ J M : ℕ, ∃ B : ℕ, ∀ M' ≤ M, ∀ m : ℕ, ∀ p h : ℕ → ℕ,
      p 0 ≤ M' →
      (∀ i < m, (p i).Prime ∧ (p (i + 1)).Prime ∧ p i % 3 = 1 ∧ p (i + 1) % 3 = 1 ∧
        0 < h i ∧ h i ≤ H ∧ Odd (h i) ∧ p (i + 1) + 1 = 2 ^ (h i) * p i) →
      ((range m).filter (fun i => 3 ≤ h i)).card ≤ J →
      p m ≤ B := by
  intro J
  induction J with
  | zero =>
    intro M
    refine ⟨2 ^ M * M + 1, ?_⟩
    intro M' hM' m p h hp0 hvalid hcard
    have hstep1 : ∀ i < m, p (i + 1) + 1 = 2 * p i := by
      intro i hi
      obtain ⟨_, _, _, _, hpos, _, hodd, heq⟩ := hvalid i hi
      have hnot3 : ¬ 3 ≤ h i := by
        intro h3
        have hmem : i ∈ (range m).filter (fun j => 3 ≤ h j) :=
          mem_filter.mpr ⟨mem_range.mpr hi, h3⟩
        have hpos_card : 0 < ((range m).filter (fun j => 3 ≤ h j)).card :=
          card_pos.mpr ⟨i, hmem⟩
        omega
      obtain ⟨d, hd⟩ := hodd
      have h1 : h i = 1 := by omega
      simpa [h1] using heq
    have hpr : ∀ i < m, (p i).Prime ∧ (p (i + 1)).Prime ∧ p i % 3 = 1 :=
      fun i hi => ⟨(hvalid i hi).1, (hvalid i hi).2.1, (hvalid i hi).2.2.1⟩
    exact unit_segment_bound (hp0.trans hM') hpr hstep1
  | succ J ih =>
    intro M
    let M1 := 2 ^ H * (2 ^ M * M + 1)
    obtain ⟨B, hB⟩ := ih M1
    refine ⟨max (2 ^ M * M + 1) B, ?_⟩
    intro M' hM' m p h hp0 hvalid hcard
    classical
    let F := (range m).filter (fun i => 3 ≤ h i)
    by_cases hF : F.Nonempty
    · let k := F.min' hF
      have hk_mem : k ∈ F := min'_mem F hF
      have hk_lt : k < m := mem_range.mp (mem_filter.mp hk_mem).1
      have hpref_step : ∀ i < k, p (i + 1) + 1 = 2 * p i := by
        intro i hi
        obtain ⟨_, _, _, _, hpos, _, hodd, heq⟩ := hvalid i (lt_trans hi hk_lt)
        have hnot3 : ¬ 3 ≤ h i := by
          intro h3
          have himem : i ∈ F := mem_filter.mpr ⟨mem_range.mpr (lt_trans hi hk_lt), h3⟩
          have hle := min'_le F i himem
          omega
        obtain ⟨d, hd⟩ := hodd
        have h1 : h i = 1 := by omega
        simpa [h1] using heq
      have hpref_pr : ∀ i < k, (p i).Prime ∧ (p (i + 1)).Prime ∧ p i % 3 = 1 :=
        fun i hi =>
          let hv := hvalid i (lt_trans hi hk_lt)
          ⟨hv.1, hv.2.1, hv.2.2.1⟩
      have hpk : p k ≤ 2 ^ M * M + 1 :=
        unit_segment_bound (hp0.trans hM') hpref_pr hpref_step
      have hpk1 : p (k + 1) ≤ M1 := by
        obtain ⟨_, _, _, _, _, hleH, _, heqk⟩ := hvalid k hk_lt
        have hpow : 2 ^ (h k) ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) hleH
        have hmul : 2 ^ (h k) * p k ≤ 2 ^ H * (2 ^ M * M + 1) := Nat.mul_le_mul hpow hpk
        dsimp only [M1]
        omega
      let m' := m - (k + 1)
      let p' : ℕ → ℕ := fun j => p (k + 1 + j)
      let h' : ℕ → ℕ := fun j => h (k + 1 + j)
      have hvalid' : ∀ j < m', (p' j).Prime ∧ (p' (j + 1)).Prime ∧ p' j % 3 = 1 ∧
          p' (j + 1) % 3 = 1 ∧ 0 < h' j ∧ h' j ≤ H ∧ Odd (h' j) ∧
          p' (j + 1) + 1 = 2 ^ (h' j) * p' j := by
        intro j hj
        have hkj : k + 1 + j < m := by omega
        have hidx : k + 1 + (j + 1) = (k + 1 + j) + 1 := by omega
        dsimp only [p', h']
        rw [hidx]
        exact hvalid (k + 1 + j) hkj
      have hcard' : ((range m').filter (fun j => 3 ≤ h' j)).card ≤ J := by
        have hinj : ∀ j ∈ (range m').filter (fun j => 3 ≤ h' j), k + 1 + j ∈ F.erase k := by
          intro j hj
          obtain ⟨hjr, hj3⟩ := mem_filter.mp hj
          have hjlt : j < m' := mem_range.mp hjr
          refine mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨mem_range.mpr (by omega), hj3⟩⟩
        have hle_erase : ((range m').filter (fun j => 3 ≤ h' j)).card ≤ (F.erase k).card := by
          apply card_le_card_of_injOn (fun j => k + 1 + j) hinj
          intro j1 _ j2 _ heq
          dsimp only at heq
          omega
        have herase : (F.erase k).card = F.card - 1 := card_erase_of_mem hk_mem
        have hFcard : F.card ≤ J + 1 := hcard
        omega
      have hpm' : p' m' ≤ B := hB M1 le_rfl m' p' h' hpk1 hvalid' hcard'
      have hpm_eq : p' m' = p m := by
        dsimp only [p', m']
        congr 1
        omega
      rw [hpm_eq] at hpm'
      exact le_trans hpm' (le_max_right _ _)
    · rw [not_nonempty_iff_eq_empty] at hF
      have hstep1 : ∀ i < m, p (i + 1) + 1 = 2 * p i := by
        intro i hi
        obtain ⟨_, _, _, _, _, _, hodd, heq⟩ := hvalid i hi
        have hnot3 : ¬ 3 ≤ h i := by
          intro h3
          have himem : i ∈ F := mem_filter.mpr ⟨mem_range.mpr hi, h3⟩
          rw [hF] at himem
          exact notMem_empty i himem
        obtain ⟨d, hd⟩ := hodd
        have h1 : h i = 1 := by omega
        simpa [h1] using heq
      have hpr : ∀ i < m, (p i).Prime ∧ (p (i + 1)).Prime ∧ p i % 3 = 1 :=
        fun i hi => ⟨(hvalid i hi).1, (hvalid i hi).2.1, (hvalid i hi).2.2.1⟩
      exact le_trans (unit_segment_bound (hp0.trans hM') hpr hstep1) (le_max_left _ _)

/-- Unitary-perfect tree descent and global 2-adic valuation budget along indexed chains. -/
def H1 : Prop :=
  ∀ n a q H : ℕ,
    a = padicValNat 2 n → Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    q.Prime → q ∣ n → q % 3 = 1 →
    ∀ m : ℕ, ∀ p h : ℕ → ℕ,
      Relation.ReflTransGen (fun u v : ℕ => v ∈ (u + 1).primeFactors.filter (3 < ·)) q (p m) →
      (∀ i < m, (p i).Prime ∧ (p (i + 1)).Prime ∧ p i % 3 = 1 ∧ p (i + 1) % 3 = 1 ∧
        0 < h i ∧ h i ≤ H ∧ Odd (h i) ∧ p (i + 1) + 1 = 2 ^ (h i) * p i) →
      (∀ i ≤ m, p i ∣ n ∧ p i + 1 ∣ 2 * n) ∧
      (∑ i ∈ Finset.range m, h i) ≤ a + 1

/-- Uniform jump-step count bound for `3 ≤ H` equipped with unitary-perfect chain invariants. -/
def H2 : Prop :=
  ∀ H L : ℕ, 3 ≤ H → ∃ J : ℕ, ∀ n a S r q : ℕ,
    a = padicValNat 2 n → a.Prime → 1000 ^ 6 < a →
    Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → 5 ∣ n → 3 * S = 2 ^ a + 1 →
    (∀ t : ℕ, t.Prime → t ∣ S → t % 3 = 1) →
    (∀ t : ℕ, t.Prime → t ∣ S → t ∣ n ∧ ¬ t * t ∣ S ∧ 2 * a ∣ t - 1) →
    (∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s ≠ t ∧ s * t ∣ S) →
    r.Prime → r ∣ S → r % 24 = 19 →
    Squarefree ((r + 1) / 4) → q.Prime → q ∣ (r + 1) / 4 →
    ¬ q ∣ S → q ∣ n → q + 1 ∣ 2 * n → q % 3 = 1 →
    ∀ m : ℕ, ∀ p h : ℕ → ℕ,
      p 0 ≤ L → 1 ≤ ((Finset.range m).filter (fun i => 3 ≤ h i)).card →
      Relation.ReflTransGen (fun u v : ℕ => v ∈ (u + 1).primeFactors.filter (3 < ·)) q (p m) →
      (∀ i < m, (p i).Prime ∧ (p (i + 1)).Prime ∧ p i % 3 = 1 ∧ p (i + 1) % 3 = 1 ∧
        0 < h i ∧ h i ≤ H ∧ Odd (h i) ∧ p (i + 1) + 1 = 2 ^ (h i) * p i) →
      (∀ i ≤ m, p i ∣ n ∧ p i + 1 ∣ 2 * n) →
      (∑ i ∈ Finset.range m, h i) ≤ a + 1 →
      ((Finset.range m).filter (fun i => 3 ≤ h i)).card ≤ J

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 H L
  by_cases hH3 : 3 ≤ H
  · obtain ⟨J, hJ⟩ := h2 H L hH3
    obtain ⟨B, hB⟩ := bounded_jumps_bound H J L
    refine ⟨B, ?_⟩
    intro n a S r q ha hap halarge hgood hker h3 h5 hS hSmod hSdvd hSsplit
      hr hrS hr24 hsq hq hqr hqnotS hqn hqplus hqmod b t hbL hdown hup
    obtain ⟨m, p, h, hp0, hpm, hvalid⟩ := reify_chain hup
    have hdown' : Relation.ReflTransGen (fun u v : ℕ => v ∈ (u + 1).primeFactors.filter (3 < ·)) q (p m) := by
      simpa [hpm] using hdown
    obtain ⟨hdvd, hsum⟩ := h1 n a q H ha hgood hker hq hqn hqmod m p h hdown' hvalid
    have hcardJ : ((range m).filter (fun i => 3 ≤ h i)).card ≤ J := by
      by_cases hpos : 1 ≤ ((range m).filter (fun i => 3 ≤ h i)).card
      · exact hJ n a S r q ha hap halarge hgood hker h3 h5 hS hSmod hSdvd hSsplit
          hr hrS hr24 hsq hq hqr hqnotS hqn hqplus hqmod m p h (hp0 ▸ hbL) hpos hdown' hvalid hdvd hsum
      · omega
    have hpmB := hB L le_rfl m p h (hp0 ▸ hbL) hvalid hcardJ
    simpa [hpm] using hpmB
  · obtain ⟨B, hB⟩ := bounded_jumps_bound H 0 L
    refine ⟨B, ?_⟩
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b t hbL _ hup
    obtain ⟨m, p, h, hp0, hpm, hvalid⟩ := reify_chain hup
    have hcard0 : ((range m).filter (fun i => 3 ≤ h i)).card ≤ 0 := by
      have hempty : (range m).filter (fun i => 3 ≤ h i) = ∅ := by
        ext i
        simp only [mem_filter, mem_range, notMem_empty, iff_false, not_and]
        intro hi h3
        have hleH := (hvalid i hi).2.2.2.2.2.1
        omega
      simp [hempty]
    have hpmB := hB L le_rfl m p h (hp0 ▸ hbL) hvalid hcard0
    simpa [hpm] using hpmB

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
