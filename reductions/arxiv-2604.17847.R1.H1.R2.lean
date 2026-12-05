import OMAReductions.R_arxiv_2604_17847_R1
import Mathlib.NumberTheory.SumTwoSquares

namespace OMA.R_arxiv_2604_17847_R1_H1_R2

open OMA.S_arxiv_2604_17847
open OMA.R_arxiv_2604_17847_R1 (finite_prime_cover_iff fixed_rank_family totient_fib_witness)

def H1 : Prop :=
  ∀ primeMod half : ℕ, primeMod.Prime → 61 < primeMod →
    ¬ primeMod ∣ (Nat.fib (pisano primeMod)).totient →
    2 * half + 1 < pisano primeMod → primeMod ∣ (Nat.fib (2 * half + 1)).totient →
    ∃ index : ℕ, 2 * index + 1 ≡ 2 * half + 1 [MOD pisano primeMod] ∧
      let norm := Nat.fib (index + 1) ^ 2 + Nat.fib index ^ 2
      (primeMod % 4 = 1 → ¬ primeMod ^ 2 ∣ norm) ∧
      ∀ factor : ℕ, factor.Prime → 4 * primeMod ∣ factor - 1 → ¬ factor ∣ norm

def H2 : Prop :=
  ∀ primeMod half probe : ℕ, primeMod.Prime → 61 < primeMod →
    ¬ primeMod ∣ (Nat.fib (pisano primeMod)).totient →
    0 < half → 2 * half < pisano primeMod → primeMod ∣ (Nat.fib (2 * half)).totient →
    0 < probe → probe ≡ half [MOD pisano primeMod] → ¬ primeMod ∣ (Nat.fib probe).totient →
    primeMod ∣ (2 * Nat.fib (probe + 1) - Nat.fib probe).totient →
    ∃ index : ℕ, 0 < index ∧ 2 * index ≡ 2 * half [MOD pisano primeMod] ∧
      ¬ primeMod ∣ (Nat.fib index).totient ∧
      ¬ primeMod ∣ (2 * Nat.fib (index + 1) - Nat.fib index).totient

lemma totient_product_at_prime {primeMod left right : ℕ} (hprime : primeMod.Prime)
    (hcommon : ¬ primeMod ∣ left.gcd right) :
    primeMod ∣ (left * right).totient ↔ primeMod ∣ left.totient ∨ primeMod ∣ right.totient := by
  constructor
  · intro hdiv
    have product := hdiv.trans (dvd_mul_left (left * right).totient (left.gcd right).totient)
    rw [Nat.totient_gcd_mul_totient_mul] at product
    exact hprime.dvd_mul.mp ((hprime.dvd_mul.mp product).resolve_right hcommon)
  · rintro (hdiv | hdiv)
    · exact hdiv.trans (Nat.totient_dvd_of_dvd (dvd_mul_right left right))
    · exact hdiv.trans (Nat.totient_dvd_of_dvd (dvd_mul_left right left))

lemma doubling_totient_iff {primeMod : ℕ} (hprime : primeMod.Prime) (hlarge : 2 < primeMod)
    (index : ℕ) : primeMod ∣ (Nat.fib (2 * index)).totient ↔
    primeMod ∣ (Nat.fib index).totient ∨
      primeMod ∣ (2 * Nat.fib (index + 1) - Nat.fib index).totient := by
  rw [Nat.fib_two_mul]
  apply totient_product_at_prime hprime
  intro common
  have first := common.trans (Nat.gcd_dvd_left _ _)
  have second := common.trans (Nat.gcd_dvd_right _ _)
  have bound : Nat.fib index ≤ 2 * Nat.fib (index + 1) := by
    have := Nat.fib_le_fib_succ (n := index)
    omega
  have sum := dvd_add second first
  rw [Nat.sub_add_cancel bound] at sum
  rcases hprime.dvd_mul.mp sum with htwo | hnext
  · have := Nat.le_of_dvd (by decide : 0 < 2) htwo
    omega
  · have both := Nat.dvd_gcd first hnext
    rw [(Nat.fib_coprime_fib_succ index).gcd_eq_one] at both
    exact hprime.not_dvd_one both

lemma odd_factor_mod_four {factor index : ℕ} (hprime : factor.Prime) (htwo : factor ≠ 2)
    (hdiv : factor ∣ Nat.fib (2 * index + 1)) : factor % 4 = 1 := by
  have hpos : 0 < Nat.fib (2 * index + 1) := Nat.fib_pos.mpr (by omega)
  have root := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime (Nat.fib_two_mul_add_one index)
    (Nat.fib_coprime_fib_succ index).symm
  have excluded := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one
    (Nat.mem_primeFactors.mpr ⟨hprime, hdiv, hpos.ne'⟩) root
  have odd := hprime.eq_two_or_odd.resolve_left htwo
  omega

lemma odd_escape_iff {primeMod : ℕ} (hprime : primeMod.Prime) (hlarge : 4 < primeMod)
    (index : ℕ) : (¬ primeMod ∣ (Nat.fib (2 * index + 1)).totient) ↔
    (primeMod % 4 = 1 → ¬ primeMod ^ 2 ∣ Nat.fib (2 * index + 1)) ∧
    ∀ factor : ℕ, factor.Prime → 4 * primeMod ∣ factor - 1 → ¬ factor ∣ Nat.fib (2 * index + 1) := by
  constructor
  · intro escape
    constructor
    · intro _ multiple
      have divides : primeMod ∣ (primeMod ^ 2).totient := by
        rw [Nat.totient_prime_pow_succ hprime 1, pow_one]
        exact dvd_mul_right _ _
      exact escape (divides.trans (Nat.totient_dvd_of_dvd multiple))
    · intro factor hp alignment multiple
      have divides : primeMod ∣ factor.totient := by
        rw [Nat.totient_prime hp]
        exact (dvd_mul_left primeMod 4).trans alignment
      exact escape (divides.trans (Nat.totient_dvd_of_dvd multiple))
  · rintro ⟨square, exclude⟩ divisibility
    rcases totient_fib_witness hprime divisibility with multiple | ⟨factor, hp, alignment, rank⟩
    · have divides := (dvd_pow_self primeMod (by decide : 2 ≠ 0)).trans multiple
      exact square (odd_factor_mod_four hprime (by omega) divides) multiple
    · have positive := Nat.pos_of_dvd_of_pos rank (by omega : 0 < 2 * index + 1)
      have indices := Nat.nonempty_of_pos_sInf (s := {item : ℕ | 0 < item ∧ factor ∣ Nat.fib item}) positive
      have least : 0 < rankOfApparition factor ∧ factor ∣ Nat.fib (rankOfApparition factor) := Nat.sInf_mem indices
      have divides := least.2.trans (Nat.fib_dvd _ _ rank)
      have hmod := alignment.symm.dvd'
      have notTwo : factor ≠ 2 := by
        rintro rfl
        exact hprime.not_dvd_one hmod
      have residue := odd_factor_mod_four hp notTwo divides
      have four : 4 ∣ factor - 1 := by omega
      have coprime : Nat.Coprime 4 primeMod := (hprime.coprime_iff_not_dvd.mpr (by
        intro small
        have := Nat.le_of_dvd (by decide : 0 < 4) small
        omega)).symm
      exact exclude factor hp (coprime.mul_dvd_of_dvd_of_dvd four hmod) divides

lemma all_residue_escapes (oddEscape : H1) (evenLift : H2) {primeMod : ℕ}
    (hprime : primeMod.Prime) (hlarge : 61 < primeMod)
    (periodBad : ¬ primeMod ∣ (Nat.fib (pisano primeMod)).totient) (residue : ℕ) :
    residue < pisano primeMod → ∃ index : ℕ, 0 < index ∧ index ≡ residue [MOD pisano primeMod] ∧
      ¬ primeMod ∣ (Nat.fib index).totient := by
  induction residue using Nat.strong_induction_on with
  | h residue earlier =>
    intro bound
    by_cases zero : residue = 0
    · subst residue
      exact ⟨pisano primeMod, bound, (dvd_refl (pisano primeMod)).modEq_zero_nat, periodBad⟩
    by_cases initial : primeMod ∣ (Nat.fib residue).totient
    · rcases Nat.mod_two_eq_zero_or_one residue with even | odd
      · let half := residue / 2
        have doubled : 2 * half = residue := by dsimp [half]; omega
        have smaller : half < residue := by dsimp [half]; omega
        have positive : 0 < half := by omega
        obtain ⟨probe, hprobe, congruent, escape⟩ := earlier half smaller (smaller.trans bound)
        by_cases filled : primeMod ∣ (2 * Nat.fib (probe + 1) - Nat.fib probe).totient
        · obtain ⟨index, pos, congr, fibGap, lucasGap⟩ :=
            evenLift primeMod half probe hprime hlarge periodBad positive (doubled ▸ bound)
              (doubled ▸ initial) hprobe congruent escape filled
          exact ⟨2 * index, by omega, doubled ▸ congr, fun witness =>
            ((doubling_totient_iff hprime (by omega) index).mp witness).elim fibGap lucasGap⟩
        · exact ⟨2 * probe, by omega, doubled ▸ congruent.mul_left 2, fun witness =>
            ((doubling_totient_iff hprime (by omega) probe).mp witness).elim escape filled⟩
      · have form : 2 * (residue / 2) + 1 = residue := by omega
        obtain ⟨index, congr, checks⟩ := oddEscape primeMod (residue / 2) hprime hlarge periodBad
          (lt_of_eq_of_lt form bound) (by rw [form]; exact initial)
        refine ⟨2 * index + 1, by omega, form ▸ congr, (odd_escape_iff hprime (by omega) index).mpr ?_⟩
        simpa only [Nat.fib_two_mul_add_one] using checks
    · exact ⟨residue, by omega, .refl _, initial⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma empty_at_59_61 {primeMod : ℕ} (hprime : primeMod.Prime) (choices : primeMod = 59 ∨ primeMod = 61) :
    S primeMod = ∅ := by
  let primes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
    73, 89, 97, 101, 107, 109, 113, 139, 149, 151, 199, 211, 233, 281, 307, 353, 421, 461, 521,
    557, 661, 797, 953, 1103, 1597, 2161, 2207, 2221, 2417, 2521, 2789, 3001, 3571, 5779, 9349,
    14503, 19489, 19801, 28657, 54833, 59369, 90481, 109441, 135721, 141961, 474541, 514229,
    6168709, 6376021, 55945741, 433494437, 2710260697, 2971215073]
  have primeEntries : ∀ factor ∈ primes, Nat.Prime factor := by norm_num [primes, List.forall_mem_cons]
  let rows : List (ℕ × ℕ) := [(59, 58), (61, 60)]
  have data : ∀ row ∈ rows, let modulus := row.1; let period := row.2
      (0 < period ∧ Nat.fib period ≡ 0 [MOD modulus] ∧ Nat.fib (period + 1) ≡ 1 [MOD modulus]) ∧
      (∀ index : Fin period, 0 < index.val → ¬ (Nat.fib index.val ≡ 0 [MOD modulus] ∧
        Nat.fib (index.val + 1) ≡ 1 [MOD modulus])) ∧
      (∀ factor ∈ primes, ¬ factor ≡ 1 [MOD modulus]) ∧
      ∀ residue : Fin period, ∃ shift : Fin 2, let index := residue.val + shift.val * period
        0 < index ∧ ¬ modulus ^ 2 ∣ Nat.fib index ∧ Nat.fib index ∣ primes.prod ^ 6 := by decide
  have matched : primeMod ∈ rows.map Prod.fst := by rcases choices with rfl | rfl <;> decide
  obtain ⟨⟨modulus, period⟩, entry, rfl⟩ := List.mem_map.mp matched
  obtain ⟨⟨positive, zeroReturn, oneReturn⟩, least, allowed, table⟩ := data _ entry
  exact OMA.R_arxiv_2604_17847_R1.empty_of_exception_table hprime
    (OMA.R_arxiv_2604_17847_R1.pisano_eq_of_certificate positive ⟨zeroReturn, oneReturn⟩ least)
    primes (fun factor member => ⟨primeEntries factor member, allowed factor member⟩) table

theorem main : H1 → H2 → OMA.R_arxiv_2604_17847_R1.H1 := by
  intro oddEscape evenLift primeMod residue hprime hlarge good _
  by_cases small : primeMod ≤ 61
  · have partition : ∀ value : Fin 62, value.val.Prime → 53 < value.val → value.val = 59 ∨ value.val = 61 := by decide
    have empty := empty_at_59_61 hprime (partition ⟨primeMod, by omega⟩ hprime hlarge)
    rw [empty] at good
    exact good.elim
  apply (finite_prime_cover_iff hprime (Nat.zero_lt_of_lt good.1)).mpr
  by_contra periodBad
  obtain ⟨index, _, congr, escape⟩ := all_residue_escapes oddEscape evenLift hprime (by omega) periodBad residue good.1
  exact escape (good.2 index congr)

lemma dyadic_tower_iff {primeMod : ℕ} (hprime : primeMod.Prime) (hlarge : 2 < primeMod)
    (height index : ℕ) : primeMod ∣ (Nat.fib (2 ^ height * index)).totient ↔
    primeMod ∣ (Nat.fib index).totient ∨ ∃ level < height,
      primeMod ∣ (2 * Nat.fib (2 ^ level * index + 1) - Nat.fib (2 ^ level * index)).totient := by
  induction height with
  | zero => simp
  | succ height earlier =>
    rw [show 2 ^ (height + 1) * index = 2 * (2 ^ height * index) by rw [pow_succ]; ring,
      doubling_totient_iff hprime hlarge, earlier]
    constructor
    · rintro ((base | ⟨level, smaller, layer⟩) | last)
      · exact Or.inl base
      · exact Or.inr ⟨level, by omega, layer⟩
      · exact Or.inr ⟨height, by omega, last⟩
    · rintro (base | ⟨level, smaller, layer⟩)
      · exact Or.inl (Or.inl base)
      · by_cases same : level = height
        · exact Or.inr (same ▸ layer)
        · exact Or.inl (Or.inr ⟨level, by omega, layer⟩)

lemma fib_determinant_mod (primeMod index : ℕ) :
    (Nat.fib (index + 1) : ZMod primeMod) ^ 2 -
      (Nat.fib index : ZMod primeMod) * (Nat.fib (index + 2) : ZMod primeMod) = (-1) ^ index := by
  induction index with
  | zero => simp
  | succ index earlier =>
    change (Nat.fib (index + 2) : ZMod primeMod) ^ 2 -
      (Nat.fib (index + 1) : ZMod primeMod) * (Nat.fib ((index + 1) + 2) : ZMod primeMod) = (-1) ^ (index + 1)
    rw [pow_succ (-1 : ZMod primeMod) index, ← earlier, Nat.fib_add_two (n := index + 1), Nat.fib_add_two (n := index)]
    push_cast
    ring

lemma two_dvd_period {primeMod : ℕ} (hlarge : 2 < primeMod) (positive : 0 < pisano primeMod) :
    2 ∣ pisano primeMod := by
  let periods := {period : ℕ | 0 < period ∧ ∀ index : ℕ,
    Nat.fib (index + period) ≡ Nat.fib index [MOD primeMod]}
  have occupied : periods.Nonempty := Nat.nonempty_of_pos_sInf positive
  have member : pisano primeMod ∈ periods := Nat.sInf_mem occupied
  have zeroReturn : Nat.fib (pisano primeMod) ≡ 0 [MOD primeMod] := by simpa using member.2 0
  have oneReturn : Nat.fib (pisano primeMod + 1) ≡ 1 [MOD primeMod] := by
    simpa only [add_comm, Nat.fib_one] using member.2 1
  have first := (ZMod.natCast_eq_natCast_iff _ _ _).mpr zeroReturn
  have second := (ZMod.natCast_eq_natCast_iff _ _ _).mpr oneReturn
  simp only [Nat.cast_zero, Nat.cast_one] at first second
  have sign : (-1 : ZMod primeMod) ^ pisano primeMod = 1 := by
    simpa [first, second] using (fib_determinant_mod primeMod (pisano primeMod)).symm
  by_contra notEven
  have odd : pisano primeMod = 2 * (pisano primeMod / 2) + 1 := by omega
  have negative : (-1 : ZMod primeMod) ^ pisano primeMod = -1 := by
    rw [odd, pow_add, pow_mul]
    norm_num
  have opposite : (1 : ZMod primeMod) = -1 := sign.symm.trans negative
  have vanish : (2 : ZMod primeMod) = 0 := by linear_combination opposite
  have divides := (ZMod.natCast_eq_zero_iff 2 primeMod).mp vanish
  have := Nat.le_of_dvd (by decide : 0 < 2) divides
  omega

lemma escape_of_target (original : OMA.R_arxiv_2604_17847_R1.H1) {primeMod residue : ℕ}
    (hprime : primeMod.Prime) (hlarge : 53 < primeMod) (bound : residue < pisano primeMod)
    (periodBad : ¬ primeMod ∣ (Nat.fib (pisano primeMod)).totient) :
    ∃ index : ℕ, 0 < index ∧ index ≡ residue [MOD pisano primeMod] ∧ ¬ primeMod ∣ (Nat.fib index).totient := by
  by_contra none
  have good : residue ∈ S primeMod := by
    refine ⟨bound, ?_⟩
    intro index congr
    by_cases zero : index = 0
    · simp [zero]
    · by_contra escape
      exact none ⟨index, by omega, congr, escape⟩
  exact periodBad ((finite_prime_cover_iff hprime (Nat.zero_lt_of_lt bound)).mp
    (original primeMod residue hprime hlarge good (fixed_rank_family hprime good periodBad)))

lemma dyadic_obligations_of_target (original : OMA.R_arxiv_2604_17847_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro primeMod half hprime hlarge periodBad bound _
    obtain ⟨index, _, congr, gap⟩ := escape_of_target original hprime (by omega) bound periodBad
    have parity : index % 2 = (2 * half + 1) % 2 :=
      congr.of_dvd (two_dvd_period (by omega) (Nat.zero_lt_of_lt bound))
    have shape : 2 * (index / 2) + 1 = index := by omega
    refine ⟨index / 2, by rwa [shape], ?_⟩
    have tests := (odd_escape_iff hprime (by omega) (index / 2)).mp (by rw [shape]; exact gap)
    simpa only [Nat.fib_two_mul_add_one] using tests
  · intro primeMod half probe hprime hlarge periodBad _ bound _ _ _ _ _
    obtain ⟨index, pos, congr, gap⟩ := escape_of_target original hprime (by omega) bound periodBad
    have parity : index % 2 = (2 * half) % 2 :=
      congr.of_dvd (two_dvd_period (by omega) (Nat.zero_lt_of_lt bound))
    have shape : 2 * (index / 2) = index := by omega
    have neither : ¬ (primeMod ∣ (Nat.fib (index / 2)).totient ∨
        primeMod ∣ (2 * Nat.fib (index / 2 + 1) - Nat.fib (index / 2)).totient) := by
      intro either
      exact gap (shape ▸ (doubling_totient_iff hprime (by omega) (index / 2)).mpr either)
    exact ⟨index / 2, by omega, by rwa [shape], fun hit => neither (.inl hit), fun hit => neither (.inr hit)⟩

end OMA.R_arxiv_2604_17847_R1_H1_R2
