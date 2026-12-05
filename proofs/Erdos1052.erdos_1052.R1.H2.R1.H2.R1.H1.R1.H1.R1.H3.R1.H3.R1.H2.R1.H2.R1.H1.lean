import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

-- Credit: @JacksonAHannan
/- The source condition gives two residues modulo 256. Each sieve entry either
   exhibits a proper divisor, certifies an incompatible period, or identifies
   one of three cases. The table and all modular powers are kernel checked. -/
namespace BinarySource

/-- Exponent bits are listed least significant first. -/
def exponent : List Bool → Nat
  | [] => 0
  | false :: tail => exponent tail + exponent tail
  | true :: tail => exponent tail + exponent tail + 1

def residue (base modulus : Nat) : List Bool → Nat
  | [] => 1 % modulus
  | bit :: tail =>
    let r := residue base modulus tail
    let square := r * r % modulus
    if bit then square * base % modulus else square

theorem residue_eq (base modulus : Nat) (bits : List Bool) :
    residue base modulus bits = base ^ exponent bits % modulus := by
  induction bits with
  | nil => rfl
  | cons bit tail ih =>
    have square : residue base modulus tail * residue base modulus tail % modulus =
        base ^ (exponent tail + exponent tail) % modulus := by
      rw [ih, Nat.pow_add, Nat.mod_mul_mod, Nat.mul_mod_mod]
    cases bit
    · exact square
    · change (residue base modulus tail * residue base modulus tail % modulus) * base % modulus =
        base ^ (exponent tail + exponent tail + 1) % modulus
      rw [square, Nat.mod_mul_mod, Nat.pow_succ]

end BinarySource

namespace SourceSieve
set_option maxRecDepth 4096 in
theorem residue_table : ∀ r : Fin 512,
    ((r.val^2+1) % 512)/2 = 1 → r.val % 256 = 1 ∨ r.val % 256 = 255 := by decide

theorem residue_class {z : ℕ} (lo : 2622 ≤ z) (phase : 256 ∣ ((z^2+1)/2)-1) :
    z % 256 = 1 ∨ z % 256 = 255 := by
  have large : 1 ≤ (z^2+1)/2 := by
    have := Nat.pow_le_pow_left lo 2
    omega
  have pm : (z^2+1)/2 % 256 = 1 := by omega
  have eq : (((z%512)^2+1)%512)/2 = 1 := by
    rw [← Nat.mod_add_mod, ← Nat.pow_mod, Nat.mod_add_mod]
    exact (Nat.mod_mul_right_div_self _ 2 256).trans pm
  have h := residue_table ⟨z%512, Nat.mod_lt _ (by decide)⟩ eq
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 512)] using h

def companion (z : ℕ) := (z^2+1)/2

inductive Evidence where
  | factor (d : ℕ)
  | period (bits : List Bool)
  | candidate

def confirms (z : ℕ) : Evidence → Bool
  | .factor d => 1 < d && ((d < z && z % d == 0) ||
      (d < companion z && companion z % d == 0))
  | .period bits => BinarySource.exponent bits % 256 == 128 &&
      BinarySource.residue 2 (companion z) bits == 1
  | .candidate => z == 40961 || z == 114689 || z == 163841

theorem odd_period_excludes {p a e : ℕ} (hbig : 2 < p)
    (multiple : 128 ∣ a) (source : p ∣ 2^a + 1)
    (phase : e % 256 = 128) (per : 2^e % p = 1) : False := by
  let w := e / 256
  have he : e = 128 * (2*w+1) := by dsimp [w]; omega
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.Erdos1052C17.no_div hbig (show Odd (2*w+1) from ⟨w, rfl⟩)
    (by simpa only [← pow_mul, ← he] using per) multiple source

theorem confirms_sound {z a : ℕ} (c : Evidence) (ok : confirms z c = true)
    (hz : z.Prime) (hp : (companion z).Prime) (hbig : 2 < companion z)
    (multiple : 128 ∣ a) (source : companion z ∣ 2^a + 1) :
    z = 40961 ∨ z = 114689 ∨ z = 163841 := by
  cases c with
  | factor d =>
    simp only [confirms, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq] at ok
    obtain ⟨hd, ⟨hlt, hmod⟩ | ⟨hlt, hmod⟩⟩ := ok
    · have h := hz.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod)
      omega
    · have h := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod)
      omega
  | period bits =>
    simp only [confirms, Bool.and_eq_true, beq_iff_eq, BinarySource.residue_eq] at ok
    exact (odd_period_excludes hbig multiple source ok.1 ok.2).elim
  | candidate =>
    simpa [confirms, or_assoc] using ok

abbrev F (d : ℕ) : Evidence := .factor d
abbrev P (bits : List Bool) : Evidence := .period bits

def rowsCheck (k : ℕ) : List (Evidence × Evidence) → Bool
  | [] => true
  | (left, right) :: tail =>
    confirms (256*k-1) left && confirms (256*k+1) right && rowsCheck (k+1) tail

theorem covered (rows : List (Evidence × Evidence)) (k j : ℕ)
    (ok : rowsCheck k rows = true) (lo : k ≤ j) (hi : j < k + rows.length) :
    (∃ c, confirms (256*j-1) c = true) ∧ (∃ c, confirms (256*j+1) c = true) := by
  induction rows generalizing k with
  | nil => simp at hi; omega
  | cons head tail ih =>
    obtain ⟨l,r⟩ := head
    simp only [rowsCheck, Bool.and_eq_true] at ok
    by_cases eq : j = k
    · subst j; exact ⟨⟨l,ok.1.1⟩,⟨r,ok.1.2⟩⟩
    · apply ih (k+1) ok.2 (by omega)
      simp only [List.length_cons] at hi
      omega


set_option maxRecDepth 8192 in
def rows : List (Evidence × Evidence) := [
  (F 5, F 3),
  (F 37, F 7),
  (F 3, P [false, false, false, false, false, false, false, true, false, true, true, false, false, false, true, false, false, true, false, true, false, true]),
  (F 5, F 3),
  (F 11, F 23),
  (F 3, F 17),
  (F 19, F 3),
  (F 17, F 11),
  (F 3, F 5),
  (F 97, F 3),
  (F 5, F 19),
  (F 3, F 43),
  (F 7, F 3),
  (F 5, F 5),
  (F 3, F 37),
  (F 5, F 3),
  (F 13, F 31),
  (F 3, F 67),
  (F 13, F 3),
  (F 7, P [false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, true, false, false, false, false, true, true, true]),
  (F 3, F 5),
  (F 41, F 3),
  (F 5, F 7),
  (F 3, F 5),
  (F 17, F 3),
  (F 5, F 13),
  (F 3, F 5),
  (F 71, F 3),
  (F 67, F 5),
  (F 3, F 7),
  (F 5, F 3),
  (F 13, F 5),
  (F 3, F 101),
  (F 7, F 3),
  (P [false, false, false, false, false, false, false, true, true, false, false, true, false, true, false, false, false, true, false, true, true, true, true, true, true], F 41),
  (F 3, F 5),
  (F 53, F 3),
  (F 11, F 181),
  (F 3, F 5),
  (F 61, F 3),
  (F 5, F 11),
  (F 3, F 5),
  (F 5, F 3),
  (F 23, F 5),
  (F 3, F 3733),
  (F 5, F 3),
  (F 13, F 5),
  (F 3, F 31),
  (F 11, F 3),
  (F 193, F 13),
  (F 3, F 7),
  (F 59, F 3),
  (F 5, F 127),
  (F 3, F 5),
  (F 7, F 3),
  (F 5, F 61),
  (F 3, F 17),
  (F 13, F 3),
  (F 17, F 5),
  (F 3, P [false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, true, false, false, true, false, false, true, true, false, false, true]),
  (F 5, F 3),
  (F 7, F 5),
  (F 3, F 11),
  (F 19, F 3),
  (F 73, F 7),
  (F 3, F 5),
  (F 23, F 3),
  (F 41, F 19),
  (F 3, F 5),
  (F 829, F 3),
  (F 5, F 89),
  (F 3, F 7),
  (F 5, F 3),
  (F 5, F 5),
  (F 3, F 47),
  (F 5, F 3),
  (F 1861, F 5),
  (F 3, F 13),
  (F 5, F 3),
  (F 17, F 13),
  (F 3, F 5),
  (F 11, F 3),
  (F 7, F 29),
  (F 3, F 5),
  (F 83, F 3),
  (F 5, F 7),
  (F 3, F 19),
  (F 5, F 3),
  (F 5, F 5),
  (F 3, P [false, false, false, false, false, false, false, true, false, false, true, true, false, false, false, false, true, false, false, false, true, true, true, false, false, true]),
  (F 5, F 3),
  (F 89, F 5),
  (F 3, F 7),
  (F 79, F 3),
  (F 13, F 17),
  (F 3, F 11),
  (F 7, F 3),
  (F 5, F 43),
  (F 3, F 5),
  (F 29, F 3),
  (F 5, F 157),
  (F 3, F 53),
  (F 5, F 3),
  (F 7, F 5),
  (F 3, F 59),
  (F 5, F 3),
  (F 61, F 7),
  (F 3, F 17),
  (F 41, F 3),
  (F 13, F 31),
  (F 3, F 5),
  (F 13, F 3),
  (F 23, F 293),
  (F 3, F 5),
  (F 11, F 3),
  (F 5, F 5),
  (F 3, F 13),
  (F 7, F 3),
  (F 5, F 5),
  (F 3, F 23),
  (F 5, F 3),
  (F 53, F 47),
  (F 3, F 79),
  (F 5, F 3),
  (F 7, F 17),
  (F 3, F 37),
  (F 17, F 3),
  (F 5, F 7),
  (F 3, F 5),
  (F 3697, F 3),
  (F 5, F 5),
  (F 3, F 5),
  (F 5, F 3),
  (F 191, F 5),
  (F 3, F 7),
  (F 5, F 3),
  (F 11, F 5),
  (F 3, F 17),
  (F 7, F 3),
  (F 19, F 11),
  (F 3, F 29),
  (F 167, F 3),
  (F 53, F 13),
  (F 3, F 5),
  (F 41, F 3),
  (F 5, F 5),
  (F 3, F 5),
  (F 11, F 3),
  (F 13, F 5),
  (F 3, .candidate),
  (F 5, F 3),
  (F 113, F 67),
  (F 3, F 41),
  (F 5, F 3),
  (F 41, F 53),
  (F 3, F 7),
  (F 17, F 3),
  (F 29, F 41),
  (F 3, F 5),
  (F 7, F 3),
  (F 5, F 5),
  (F 3, F 11),
  (F 67, F 3),
  (F 5, F 5),
  (F 3, F 71),
  (F 5, F 3),
  (F 7, F 113),
  (F 3, F 11257),
  (F 5, F 3),
  (F 11, F 7),
  (F 3, F 5),
  (F 29, F 3),
  (F 79, F 11),
  (F 3, F 5),
  (F 13, F 3),
  (F 5, F 17),
  (F 3, F 7),
  (F 17, F 3),
  (F 5, F 5),
  (F 3, F 127),
  (F 5, F 3),
  (F 23, F 13),
  (F 3, P [false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, true, false, false, false, true, false, false, true]),
  (F 5, F 3),
  (F 37, F 29),
  (F 3, F 5),
  (F 29, F 3),
  (F 7, F 173),
  (F 3, F 5),
  (F 13, F 3),
  (F 5, F 7),
  (F 3, F 5),
  (F 157, F 3),
  (F 5, F 5),
  (F 3, F 11),
  (F 5, F 3),
  (F 19, F 197),
  (F 3, F 7),
  (F 5, F 3),
  (P [false, false, false, false, false, false, false, true, true, true, false, true, false, false, true, false, false, false, false, true, false, false, false, true, true, false, true, false, true], F 37),
  (F 3, F 19),
  (F 7, F 3),
  (F 11, F 31),
  (F 3, F 5),
  (F 23, F 3),
  (F 5, F 11),
  (F 3, F 73),
  (F 5, F 3),
  (F 7, F 5),
  (F 3, F 17),
  (F 5, F 3),
  (F 17, F 7),
  (F 3, F 29),
  (F 11, F 3),
  (F 239, F 229),
  (F 3, F 47),
  (F 53, F 3),
  (F 5, F 2749),
  (F 3, F 5),
  (F 97, F 3),
  (F 5, F 13),
  (F 3, F 5),
  (F 7, F 3),
  (F 37, F 5),
  (F 3, P [false, false, false, false, false, false, false, true, true, false, true, false, true, true, false, true, false, true, true, true, false, true, true, true, true, false, true, false, true, true]),
  (F 5, F 3),
  (F 13, F 17),
  (F 3, F 11),
  (F 17, F 3),
  (F 7, F 373),
  (F 3, F 103),
  (F 41, F 3),
  (F 5, F 7),
  (F 3, F 5),
  (F 19, F 3),
  (F 5, F 71),
  (F 3, F 37),
  (F 5, F 3),
  (F 5, F 5),
  (F 3, F 7),
  (F 5, F 3),
  (F 31, F 5),
  (F 3, F 239),
  (F 7, F 3),
  (F 29, F 97),
  (F 3, F 5),
  (F 11, F 3),
  (F 5, F 257),
  (F 3, F 5),
  (F 101, F 3),
  (F 5, F 109),
  (F 3, F 5),
  (F 13, F 3),
  (F 19, F 5),
  (F 3, F 179),
  (F 5, F 3),
  (F 677, F 29),
  (F 3, F 19),
  (F 5, F 3),
  (F 29, F 13),
  (F 3, F 7),
  (F 179, F 3),
  (F 17, F 47),
  (F 3, F 5),
  (F 7, F 3),
  (F 5, F 5),
  (F 3, F 5),
  (F 5, F 3),
  (F 11, F 5),
  (F 3, F 43),
  (F 5, F 3),
  (F 7, F 11),
  (F 3, F 13),
  (F 23, F 3),
  (F 241, F 7),
  (F 3, F 211),
  (F 13, F 3),
  (F 5, F 17),
  (F 3, F 5),
  (F 11, F 3),
  (F 5, F 23),
  (F 3, F 7),
  (F 107, F 3),
  (F 73, F 5),
  (F 3, F 173),
  (F 5, F 3),
  (P [false, false, false, false, false, false, false, true, true, true, false, true, false, true, false, true, true, true, false, false, false, true, false, false, false, true, true, false, true, false, true], F 139),
  (F 3, F 13),
  (F 5, F 3),
  (F 61, F 157),
  (F 3, F 251),
  (F 13, F 3),
  (F 7, F 53),
  (F 3, F 5),
  (F 28621, F 3),
  (F 5, F 7),
  (F 3, F 5),
  (F 37, F 3),
  (F 5, F 5),
  (F 3, F 61),
  (F 5, F 3),
  (F 11, F 5),
  (F 3, F 7),
  (F 31, F 3),
  (F 13, F 11),
  (F 3, F 5),
  (F 7, F 3),
  (F 127, F 17),
  (F 3, F 5),
  (F 17, F 3),
  (F 5, F 37),
  (F 3, F 13),
  (F 11, F 3),
  (F 7, F 5),
  (F 3, F 19),
  (F 5, F 3),
  (F 97, F 7),
  (F 3, F 233),
  (F 5, F 3),
  (F 23, P [false, false, false, false, false, false, false, true, false, true, false, false, true, false, true, true, false, false, true, true, false, true, false, false, true, false, true, false, true, true]),
  (F 3, F 5),
  (F 113, F 3),
  (F 5, F 163),
  (F 3, F 5),
  (F 191, F 3),
  (F 5, F 5),
  (F 3, F 11),
  (F 7, F 3),
  (F 5, F 5),
  (F 3, F 29),
  (F 5, F 3),
  (F 29, F 5),
  (F 3, F 277),
  (F 83, F 3),
  (F 7, F 53),
  (F 3, F 101),
  (F 211, F 3),
  (F 5, F 7),
  (F 3, F 5),
  (P [false, false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, true, false, true, true, true, true, false, true, true, true], F 3),
  (F 5, F 59),
  (F 3, F 97),
  (F 23, F 3),
  (F 13, F 5),
  (F 3, F 7),
  (F 5, F 3),
  (F 59, F 5),
  (F 3, F 37),
  (F 7, F 3),
  (F 157, F 23),
  (F 3, F 13),
  (F 17, F 3),
  (F 5, F 19),
  (F 3, F 5),
  (F 41, F 3),
  (F 5, F 43),
  (F 3, F 47),
  (F 5, F 3),
  (F 5, F 5),
  (F 3, F 11),
  (F 5, F 3),
  (F 2161, F 5),
  (F 3, F 17),
  (F 67, F 3),
  (F 17, P [false, false, false, false, false, false, false, true, true, true, false, true, true, true, true, true, false, false, true, false, true, false, true, false, true, false, false, true, false, false, false, true]),
  (F 3, F 7),
  (F 103, F 3),
  (F 11, F 41),
  (F 3, F 5),
  (F 7, F 3),
  (F 5, F 11),
  (F 3, F 19),
  (F 5, F 3),
  (F 197, F 5),
  (F 3, F 13),
  (F 5, F 3),
  (F 7, F 13),
  (F 3, F 71),
  (F 11, F 3),
  (P [false, false, false, false, false, false, false, true, false, true, true, true, true, false, false, false, false, false, true, false, false, false, true, false, false, true, false, true, false, false, true], F 7),
  (F 3, F 199),
  (F 17, F 3),
  (F 13, F 37),
  (F 3, F 5),
  (F 13, F 3),
  (F 5, F 5),
  (F 3, F 7),
  (F 139, F 3),
  (F 23, F 5),
  (F 3, F 13),
  (F 5, F 3),
  (F 317, F 5),
  (F 3, F 11),
  (F 5, F 3),
  (F 199, P [false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, true, true, true, true, false, true, false, false, false, false, false, false, false, true, false, true]),
  (F 3, F 23),
  (F 31, F 3),
  (F 7, F 149),
  (F 3, F 5),
  (P [false, false, false, false, false, false, false, true, true, false, false, true, true, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, true, false, true], F 3),
  (F 5, F 7),
  (F 3, F 29),
  (F 5, F 3),
  (F 5, F 5),
  (F 3, F 131),
  (F 5, F 3),
  (F 13, F 5),
  (F 3, F 7),
  (F 13, F 3),
  (F 79, F 19),
  (F 3, F 5),
  (F 7, F 3),
  (F 5, P [false, false, false, false, false, false, false, true, true, true, false, false, true, false, false, false, true, false, true, true, true, true, false, true, false, true, true, true, false, true, false, true]),
  (F 3, F 5),
  (F 12101, F 3),
  (F 5, F 13),
  (F 3, F 5),
  (F 5, F 3),
  (F 7, F 5),
  (F 3, F 31),
  (F 5, F 3),
  (F 13, F 7),
  (F 3, F 97),
  (F 5, F 3),
  (F 19, F 193),
  (F 3, F 11),
  (F 617, F 3),
  (F 31, F 61),
  (F 3, F 5),
  (F 73, F 3),
  (F 5, F 17),
  (F 3, F 5),
  (F 7, F 3),
  (F 11, F 5),
  (F 3, F 17),
  (F 5, F 3),
  (F 41, F 11),
  (F 3, .candidate),
  (F 137, F 3),
  (F 7, F 13),
  (F 3, F 263),
  (F 251, F 3),
  (F 89, F 7),
  (F 3, F 5),
  (F 11, F 3),
  (F 5, F 107),
  (F 3, F 5),
  (F 13, F 3),
  (F 5, F 5),
  (F 3, F 7),
  (F 5, F 3),
  (F 101, F 5),
  (F 3, F 13),
  (F 7, F 3),
  (P [false, false, false, false, false, false, false, true, true, true, true, false, true, false, true, false, true, true, true, false, false, true, false, false, true, true, false, false, true, false, true, true], F 13),
  (F 3, F 5),
  (F 67153, F 3),
  (F 23, F 173),
  (F 3, F 5),
  (F 4421, F 3),
  (F 5, F 5),
  (F 3, F 5),
  (F 19, F 3),
  (F 5, F 5),
  (F 3, F 17),
  (F 5, F 3),
  (F 11, F 19),
  (F 3, F 13),
  (F 47, F 3),
  (F 103, F 11),
  (F 3, F 7),
  (F 163, F 3),
  (F 61, F 53),
  (F 3, F 5),
  (F 7, F 3),
  (F 5, F 83),
  (F 3, F 5),
  (F 11, F 3),
  (F 5, F 5),
  (F 3, F 73),
  (F 5, F 3),
  (F 7, F 17),
  (F 3, F 61),
  (F 17, F 3),
  (F 13, F 7),
  (F 3, F 19),
  (F 13, F 3),
  (F 5, F 23),
  (F 3, F 5),
  (F 31, F 3),
  (F 5, F 5),
  (F 3, F 7),
  (F 5, F 3),
  (F 5, F 5),
  (F 3, F 17),
  (F 5, F 3),
  (F 107, F 5),
  (F 3, F 47),
  (F 5, F 3),
  (F 11, F 137),
  (F 3, F 5),
  (F 13, F 3),
  (F 7, F 11),
  (F 3, F 5),
  (F 17, F 3),
  (F 5, F 7),
  (F 3, F 13),
  (F 5, F 3),
  (F 5, F 5),
  (F 3, F 1949),
  (F 5, F 3),
  (F 64153, F 5),
  (F 3, F 7),
  (F 53, F 3),
  (F 13, P [false, false, false, false, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, false, true, false, false, true, false, true, true, false, false, false, false, true]),
  (F 3, F 17),
  (F 7, F 3),
  (F 17, F 29),
  (F 3, F 5),
  (F 19, F 3),
  (F 5, F 5),
  (F 3, F 5),
  (F 5, F 3),
  (F 7, F 5),
  (F 3, F 11),
  (F 5, F 3),
  (F 23, F 7),
  (F 3, F 43),
  (F 5, F 3),
  (P [false, false, false, false, false, false, false, true, false, false, true, true, true, true, false, true, false, false, false, false, true, true, false, false, true, true, true, false, false, false, true], P [false, false, false, false, false, false, false, true, true, true, false, false, false, false, true, false, true, false, false, false, true, true, false, false, true, true, true, false, false, false, true]),
  (F 3, F 5),
  (F 89, F 3),
  (F 11, F 13),
  (F 3, F 5),
  (F 17, F 3),
  (F 5, F 11),
  (F 3, F 233),
  (F 7, F 3),
  (F 13, F 5),
  (F 3, F 103),
  (F 5, F 3),
  (F 1289, F 251),
  (F 3, F 19),
  (F 11, F 3),
  (F 7, F 47),
  (F 3, F 13),
  (F 113, F 3),
  (F 211, F 7),
  (F 3, F 5),
  (F 23, F 3),
  (F 5, F 5),
  (F 3, F 5),
  (F 101, F 3),
  (F 5, F 5),
  (F 3, F 7),
  (F 5, F 3),
  (F 37, F 23),
  (F 3, F 11),
  (F 7, F 3),
  (F 41, F 337),
  (F 3, F 127),
  (F 127, F 3),
  (F 47, F 383),
  (F 3, F 5),
  (F 13, F 3),
  (F 5, F 5),
  (F 3, F 17),
  (F 79, F 3),
  (F 17, F 5),
  (F 3, F 37),
  (F 5, F 3),
  (P [false, false, false, false, false, false, false, true, false, true, true, true, false, true, true, true, true, true, false, false, false, true, true, false, true, false, true, false, false, true, false, true], F 13),
  (F 3, F 41),
  (F 5, F 3),
  (F 98873, F 31),
  (F 3, F 7),
  (F 11, F 3),
  (F 13, F 109),
  (F 3, F 5),
  (F 7, F 3),
  (F 5, F 19),
  (F 3, F 5),
  (F 31, F 3),
  (F 5, F 5),
  (F 3, F 13),
  (F 5, F 3),
  (F 7, F 5),
  (F 3, F 17),
  (F 5, F 3),
  (F 269, F 7),
  (F 3, F 11),
  (F 37, F 3),
  (F 29, P [false, false, false, false, false, false, false, true, true, false, true, true, false, true, true, false, true, true, true, false, true, false, false, false, true, true, false, false, false, true, true, false, true]),
  (F 3, F 5),
  (F 61, F 3),
  (F 5, F 5),
  (F 3, F 7),
  (F 317, F 3),
  (F 11, F 5),
  (F 3, F 19),
  (F 5, F 3),
  (F 13, F 11),
  (F 3, F 23),
  (F 13, F 3),
  (F 313, F 29),
  (F 3, F 31),
  (F 17, F 3),
  (F 7, F 19801),
  (F 3, F 5),
  (F 11, F 3),
  (F 5, F 7),
  (F 3, F 5),
  (F 43, F 3),
  (F 31, F 5),
  (F 3, P [false, false, false, false, false, false, false, true, false, false, false, true, true, true, true, false, true, false, false, true, true, true, true, false, true, false, true, true, true, true, true, false, true]),
  (F 5, F 3),
  (F 13, F 151),
  (F 3, F 7),
  (F 23, F 3),
  (F 17, F 29),
  (F 3, F 67),
  (F 7, F 3),
  (F 131, F 347),
  (F 3, F 5),
  (F 149, F 3),
  (F 5, F 23),
  (F 3, F 313),
  (F 5, F 3),
  (F 7, F 5),
  (F 3, .candidate),
  (F 5, F 3),
  (F 11, F 7),
  (F 3, F 97),
  (F 19, F 3),
  (F 163, F 11),
  (F 3, F 59),
  (F 17, F 3),
  (F 5, F 19),
  (F 3, F 5),
  (P [false, false, false, false, false, false, false, true, true, false, true, true, true, false, true, true, true, true, false, true, false, false, true, false, false, true, true, true, false, false, true, true], F 3),
  (F 5, F 5),
  (F 3, F 83),
  (F 7, F 3),
  (F 5, F 5),
  (F 3, F 73),
  (F 5, F 3),
  (F 79, F 5),
  (F 3, F 13),
  (F 73, F 3),
  (F 7, F 13),
  (F 3, F 5),
  (F 53, F 3),
  (F 19, F 7),
  (F 3, F 5),
  (F 577, F 3),
  (F 5, F 5),
  (F 3, F 11),
  (F 5, F 3),
  (F 5, F 5),
  (F 3, F 7),
  (F 5, F 3),
  (F 61, F 71),
  (F 3, F 13),
  (F 7, F 3),
  (F 11, F 13),
  (F 3, F 61),
  (F 71, F 3),
  (F 37, F 11),
  (F 3, F 5),
  (F 37, F 3),
  (F 5, F 5),
  (F 3, F 23),
  (F 53, F 3),
  (F 5, F 5),
  (F 3, F 113),
  (F 5, F 3),
  (F 397, F 5),
  (F 3, F 13),
  (F 5, F 3),
  (F 29, P [false, false, false, false, false, false, false, true, false, false, true, true, false, true, false, false, true, false, false, true, true, true, true, false, false, false, false, true, false, true, true, true]),
  (F 3, F 7),
  (F 13, F 3),
  (F 41, F 37),
  (F 3, F 5),
  (F 7, F 3),
  (F 5, F 17),
  (F 3, F 109),
  (F 17, F 3),
  (F 127, F 5),
  (F 3, F 11),
  (F 5, F 3),
  (F 7, F 29),
  (F 3, P [false, false, false, false, false, false, false, true, true, true, true, true, true, false, false, true, true, false, false, false, false, true, false, true, false, true, false, false, false, true, true, true, true]),
  (F 229, F 3),
  (F 13, F 7),
  (F 3, F 149),
  (F 241, F 3),
  (F 11, F 211),
  (F 3, F 5),
  (F 2017, F 3),
  (F 5, F 11),
  (F 3, F 7),
  (F 349, F 3),
  (F 47, F 5),
  (F 3, P [false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, true, true, true, true, true, true, true, false, false, true, true, false, false, true, true, true, true, true]),
  (F 5, F 3),
  (F 31, F 173),
  (F 3, F 269),
  (F 11, F 3),
  (F 19, F 877),
  (F 3, F 5),
  (F 109, F 3),
  (F 7, F 13),
  (F 3, F 5),
  (F 89, F 3),
  (F 5, F 7),
  (F 3, F 5),
  (F 227, F 3),
  (F 431, F 5),
  (F 3, F 17),
  (F 5, F 3),
  (F 17, F 5),
  (F 3, F 7),
  (F 41, F 3),
  (P [false, false, false, false, false, false, false, true, false, false, false, false, true, false, true, true, false, true, true, true, false, false, false, true, true, true, true, true, false, false, false, false, false, true], F 83),
  (F 3, F 5),
  (F 7, F 3),
  (F 5, F 13),
  (F 3, F 5),
  (F 64333, F 3),
  (F 5, F 5),
  (F 3, F 41),
  (F 5, F 3),
  (F 7, F 5),
  (F 3, F 269),
  (F 5, F 3),
  (P [false, false, false, false, false, false, false, true, false, true, false, true, false, false, true, true, false, false, true, true, false, true, true, true, false, false, false, false, false, true, false, false, false, true], F 7),
  (F 3, F 53),
  (F 17, F 3),
  (F 37, F 101),
  (F 3, F 13),
  (F 11, F 3),
  (F 5, F 43),
  (F 3, F 5),
  (F 347, F 3),
  (F 5, F 103),
  (F 3, F 5),
  (F 7, F 3),
  (F 83, F 5),
  (F 3, F 29),
  (F 5, F 3),
  (F 17, F 19),
  (F 3, F 37),
  (F 131, F 3),
  (F 7, F 37),
  (F 3, F 11),
  (F 23, F 3),
  (F 421, F 7),
  (F 3, F 5),
  (F 13, F 3),
  (F 5, F 31),
  (F 3, F 257),
  (F 5, F 3),
  (F 11, F 5),
  (F 3, F 7),
  (F 5, F 3),
  (F 19, F 11),
  (F 3, F 151),
  (F 7, F 3),
  (F 41, F 233),
  (F 3, F 17),
  (F 61, F 3),
  (F 13, F 41),
  (F 3, F 5),
  (F 11, F 3),
  (F 5, F 311),
  (F 3, F 5),
  (F 61, F 3),
  (F 37, F 5),
  (F 3, F 13),
  (F 5, F 3),
  (F 29, F 5),
  (F 3, F 89),
  (F 181, F 3),
  (F 43, F 271),
  (F 3, F 7),
  (F 373, F 3),
  (F 281, F 17),
  (F 3, F 5),
  (F 7, F 3),
  (F 5, F 53),
  (F 3, F 31),
  (F 199, F 3),
  (F 5, F 5),
  (F 3, F 13),
  (F 5, F 3),
  (F 7, F 5),
  (F 3, F 131),
  (F 13, F 3),
  (F 31, F 7),
  (F 3, F 191),
  (F 97, F 3),
  (F 23, P [false, false, false, false, false, false, false, true, false, true, true, false, true, false, true, true, true, true, false, true, true, true, true, false, true, false, true, false, false, false, false, true, false, true]),
  (F 3, F 5),
  (F 19, F 3),
  (F 5, F 13),
  (F 3, F 7),
  (F 11, F 3),
  (F 71, F 5),
  (F 3, F 23),
  (F 5, F 3),
  (F 13, F 163),
  (F 3, F 59),
  (F 5, F 3),
  (F 11897, F 127),
  (F 3, F 5),
  (F 109, F 3),
  (F 7, F 17),
  (F 3, F 5),
  (F 17, F 3),
  (F 5, F 7),
  (F 3, F 11),
  (F 5, F 3),
  (F 17, F 5),
  (F 3, F 181),
  (F 5, F 3),
  (F 353, F 47),
  (F 3, F 7),
  (F 5, F 3),
  (F 11, F 359),
  (F 3, F 5),
  (F 7, F 3),
  (F 67, F 11),
  (F 3, F 5),
  (P [false, false, false, false, false, false, false, true, true, false, false, true, true, false, false, true, false, false, false, true, false, false, true, false, true, false, false, true, true, true, false, true, false, true], F 3),
  (F 5, F 5),
  (F 3, F 29),
  (F 13, F 3),
  (F 7, F 5),
  (F 3, F 167),
  (F 5, F 3),
  (F 41, F 7),
  (F 3, F 139),
  (F 5, F 3),
  (F 47, F 13),
  (F 3, F 419),
  (F 41, F 3),
  (F 5, P [false, false, false, false, false, false, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, true, false, true, true, true, false, false, true, true, false, true]),
  (F 3, F 5),
  (F 137, F 3),
  (F 5, F 227),
  (F 3, F 5),
  (F 7, F 3),
  (F 29, F 5),
  (F 3, F 11),
  (F 5, F 3),
  (F 81509, F 5),
  (F 3, F 13),
  (F 269, F 3),
  (F 7, F 283),
  (F 3, F 5),
  (F 19, F 3),
  (F 11, F 7),
  (F 3, F 5),
  (F 17497, F 3),
  (F 5, F 11),
  (F 3, F 5),
  (F 73, F 3),
  (F 5, F 5),
  (F 3, F 7),
  (F 5, F 3),
  (F 23, F 43),
  (F 3, F 17),
  (F 7, F 3),
  (F 17, F 71),
  (F 3, F 5),
  (F 13, F 3),
  (F 59, F 281),
  (F 3, F 5),
  (F 71, F 3),
  (F 5, F 5),
  (F 3, F 5),
  (F 29, F 3),
  (F 79, F 5),
  (F 3, F 19),
  (F 5, F 3),
  (F 73, F 277),
  (F 3, F 11),
  (F 5, F 3),
  (F 13, F 17),
  (F 3, F 7),
  (F 17, F 3),
  (F 31, P [false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, true, true, true, false, false, true, false, false, false, true, true, true, false, false, false, true, true]),
  (F 3, F 5),
  (F 7, F 3),
  (F 5, F 41),
  (F 3, F 13),
  (F 191, F 3),
  (F 97, F 5),
  (F 3, F 401),
  (F 5, F 3),
  (F 7, F 23),
  (F 3, F 37),
  (F 5, F 3),
  (F 13, F 7),
  (F 3, F 421),
  (F 11, F 3),
  (F 5, F 13),
  (F 3, F 5),
  (F 229, F 3),
  (F 5, F 137),
  (F 3, F 7),
  (F 5, F 3),
  (F 43, F 5),
  (F 3, F 43),
  (F 5, F 3),
  (F 307, F 5),
  (F 3, F 353),
  (F 19, F 3),
  (F 15497, F 17),
  (F 3, F 11),
  (F 17, F 3),
  (F 7, F 13),
  (F 3, F 5),
  (F 107, F 3),
  (F 5, F 7),
  (F 3, F 5),
  (F 109, F 3),
  (F 11, F 5),
  (F 3, F 39937),
  (F 5, F 3),
  (F 239, F 11),
  (F 3, F 7),
  (F 5, F 3),
  (F 853, P [false, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, true, false, true, true, false, false, false, false, false, false, true, false, true, true, false, true, true]),
  (F 3, F 13),
  (F 7, F 3),
  (F 19, F 13),
  (F 3, F 5),
  (F 11, F 3),
  (F 5, F 17),
  (F 3, F 19),
  (F 17, F 3),
  (F 7, F 5),
  (F 3, F 17),
  (F 5, F 3),
  (F 409, F 7),
  (F 3, F 23),
  (F 383, F 3),
  (F 277, F 53),
  (F 3, F 5),
  (P [false, false, false, false, false, false, false, true, true, true, true, true, false, false, false, true, true, true, true, true, true, false, true, true, true, true, false, false, false, false, true, true, true], F 3),
  (F 5, F 29),
  (F 3, F 5),
  (F 13, F 3),
  (F 5, F 67),
  (F 3, F 5),
  (F 7, F 3),
  (F 5, F 5),
  (F 3, F 239),
  (F 5, F 3),
  (F 11, F 13),
  (F 3, F 997),
  (F 23, F 3),
  (F 7, F 11),
  (F 3, F 5)]

set_option maxRecDepth 8192 in
theorem rows_length : rows.length = 966 := by decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem rows_valid : rowsCheck 11 rows = true := by decide


theorem three_candidates {z a : ℕ} (hz : z.Prime) (lo : 2622 ≤ z) (hi : z < 250100)
    (hp : (companion z).Prime) (multiple : 128 ∣ a) (source : companion z ∣ 2^a+1) :
    z = 40961 ∨ z = 114689 ∨ z = 163841 := by
  have hsq := Nat.pow_le_pow_left lo 2
  have hbig : 2 < companion z := by unfold companion; omega
  have hphase := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.binary_phase hp hbig multiple source
  have hc : ∃ c, confirms z c = true := by
    rcases residue_class lo hphase with plus | minus
    · let k := z / 256
      have eq : 256*k+1 = z := by dsimp [k]; omega
      have h := (covered rows 11 k rows_valid (by omega) (by rw [rows_length]; omega)).2
      rwa [eq] at h
    · let k := z / 256 + 1
      have eq : 256*k-1 = z := by dsimp [k]; omega
      have h := (covered rows 11 k rows_valid (by omega) (by rw [rows_length]; omega)).1
      rwa [eq] at h
  obtain ⟨c, hc⟩ := hc
  exact confirms_sound c hc hz hp hbig multiple source


def digits : ℕ → ℕ → List Bool
  | 0, _ => []
  | fuel+1, e => (e % 2 == 1) :: digits fuel (e/2)

theorem digits_value (fuel e : ℕ) (fit : e < 2^fuel) :
    BinarySource.exponent (digits fuel e) = e := by
  induction fuel generalizing e with
  | zero =>
    simp only [Nat.pow_zero] at fit
    change 0 = e
    omega
  | succ k ih =>
    rw [pow_succ] at fit
    have tail := ih (e/2) (by omega)
    by_cases odd : e % 2 = 1
    · simp only [digits, odd, beq_self_eq_true, BinarySource.exponent, tail]
      omega
    · have he : e % 2 = 0 := by omega
      simp only [digits, he, show ((0:ℕ) == 1) = false by decide, BinarySource.exponent, tail]
      omega

def pow32 (p e : ℕ) := BinarySource.residue 2 p (digits 32 e)

theorem pow32_one {p e : ℕ} (hp : 1 < p) (he : e < 2^32) :
    (2 : ZMod p)^e = 1 ↔ pow32 p e = 1 := by
  rw [pow32, BinarySource.residue_eq, digits_value _ _ he]
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Nat.mod_eq_of_lt hp] using
    ZMod.natCast_eq_natCast_iff' (2^e) 1 p

theorem in_factors {q : ℕ} (hq : q.Prime) (f : List ℕ)
    (primes : ∀ t ∈ f, Nat.Prime t) (divides : q ∣ f.prod) : q ∈ f := by
  induction f with
  | nil => exact (hq.not_dvd_one divides).elim
  | cons p tail ih =>
    have ok : p.Prime ∧ ∀ t ∈ tail, Nat.Prime t := List.forall_mem_cons.mp primes
    rcases hq.dvd_mul.mp divides with first | rest
    · have eq := (Nat.prime_dvd_prime_iff_eq hq ok.1).mp first
      simp [eq]
    · exact List.mem_cons_of_mem _ (ih ok.2 rest)

theorem order_certificate {p b : ℕ} (f : List ℕ) (hp : 1 < p) (pos : 0 < b) (size : b < 2^32)
    (factors : b = f.prod) (primes : ∀ t ∈ f, Nat.Prime t)
    (period : pow32 p b = 1)
    (shorter : f.all (fun q => pow32 p (b/q) != 1) = true) :
    orderOf (2 : ZMod p) = b := by
  apply orderOf_eq_of_pow_and_pow_div_prime pos ((pow32_one hp size).mpr period)
  intro q prime divides one
  have test := List.all_eq_true.mp shorter q (in_factors prime f primes (factors ▸ divides))
  have value := (pow32_one hp ((Nat.div_le_self _ _).trans_lt size)).mp one
  simp [value] at test

set_option maxRecDepth 8192 in
theorem first_order : orderOf (2 : ZMod 838901761) = 104862720 :=
  order_certificate [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 6827] (by decide) (by decide) (by decide) (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem second_order : orderOf (2 : ZMod 6576783361) = 411048960 :=
  order_certificate [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 3823] (by decide) (by decide) (by decide) (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem third_order : orderOf (2 : ZMod 13421936641) = 39946240 :=
  order_certificate [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 47, 83] (by decide) (by decide) (by decide) (by decide) (by norm_num [List.forall_mem_cons]) (by decide) (by decide)

theorem half_period {p a b : ℕ} (hp : 2 < p) (source : p ∣ 2^a+1)
    (order : orderOf (2 : ZMod p) = 2*b) : 2^b+1 ∣ 2^a+1 := by
  let : Fact (2 < p) := ⟨hp⟩
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr source
  push_cast at zero
  have neg : (2 : ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left zero
  have double : (2 : ZMod p)^(2*a) = 1 := by rw [Nat.mul_comm, pow_mul, neg]; norm_num
  have divides := orderOf_dvd_of_pow_eq_one double
  rw [order] at divides
  have hba : b ∣ a := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp divides
  obtain ⟨k, rfl⟩ := hba
  have odd : Odd k := by
    by_contra no
    have ev : Even k := Nat.not_odd_iff_even.mp no
    obtain ⟨l, hl⟩ := ev
    have full : orderOf (2 : ZMod p) ∣ b*k := by
      rw [order]; exact ⟨l, by rw [hl, Nat.mul_add, Nat.two_mul, Nat.add_mul]⟩
    exact ZMod.neg_one_ne_one (neg.symm.trans (orderOf_dvd_iff_pow_eq_one.mp full))
  simpa only [one_pow, ← pow_mul] using odd.nat_add_dvd_pow_add_pow (2^b) 1


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
  (below_min unique_supply)

/-- The odd unitary-divisor factor at 2 divides n whenever the source is possible. -/
theorem binary_block {n P : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (large : 2 < P) (source : P ∣ 2^(padicValNat 2 n)+1) : 2^(padicValNat 2 n)+1 ∣ n := by
  have nonzero : padicValNat 2 n ≠ 0 := by
    intro zero
    rw [zero] at source
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) large) source
  have two : 2 ∣ n := by
    by_contra h
    exact nonzero (padicValNat.eq_zero_of_not_dvd h)
  have factor := Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p ^ n.factorization p)
    (Nat.prime_two.mem_primeFactors two good.2.ne')
  rw [prod_eq_two_mul good, Nat.factorization_def _ Nat.prime_two, Nat.add_comm 1] at factor
  have odd : Odd (2^(padicValNat 2 n)+1) :=
    (even_iff_two_dvd.mpr (dvd_pow_self 2 nonzero)).add_one
  exact odd.coprime_two_right.dvd_of_dvd_mul_left factor

theorem fixed_mod_dvd {q e : ℕ} (size : e < 2^32) (hit : pow32 q e + 1 = q) :
    q ∣ 2^e + 1 := by
  rw [pow32, BinarySource.residue_eq, digits_value _ _ size] at hit
  exact Nat.dvd_of_mod_eq_zero ((Nat.mod_add_mod _ _ _).symm.trans
    ((congrArg (fun t => t % q) hit).trans (Nat.mod_self q)))

theorem collision {n z c s r : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (simple : ∀ q ∈ n.primeFactors, q ≠ 2 → q < z → n.factorization q = 1)
    (pc : c.Prime) (ps : s.Prime) (pr : r.Prime)
    (dc : c ∣ n) (ds : s ∣ n) (dr : r ∣ n)
    (nc : c ≠ 2) (ns : s ≠ 2) (nr : r ≠ 2)
    (lc : c < z) (ls : s < z) (lr : r < z) (different : r ≠ s)
    (one : c ∣ s+1) (two : c ∣ r+1) : False := by
  have ms := ps.mem_primeFactors ds good.2.ne'
  have mr := pr.mem_primeFactors dr good.2.ne'
  have forbid := unique_supply good pc nc (simple _ (pc.mem_primeFactors dc good.2.ne') nc lc)
    ms mr different (by simpa [simple _ ms ns ls] using one)
  exact forbid (by simpa [simple _ mr nr lr] using two)

theorem transfer_solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z n S hz lo hi good hs least multiple seeds hp source
  have hsq := Nat.pow_le_pow_left lo 2
  have large : 2 < (z^2+1)/2 := by omega
  have block := binary_block good large source
  have simple := below_min good hs least
  rcases three_candidates hz lo hi hp multiple source with rfl | rfl | rfl
  · refine ⟨rfl, ?_⟩
    have transfer := half_period (p := 838901761) (b := 52431360)
      (by decide) source first_order
    exact transfer.trans block
  · have transfer := half_period (p := 6576783361) (b := 205524480)
      (by decide) source second_order
    have aux : 61441 ∣ 2^205524480+1 :=
      fixed_mod_dvd (by decide) (by decide)
    exact (collision (c := 31) (s := 991) (r := 61441) good simple
      (by norm_num) (by norm_num) (by norm_num)
      (seeds _ (by decide)) (seeds _ (by decide)) (aux.trans (transfer.trans block))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).elim
  · have transfer := half_period (p := 13421936641) (b := 19973120)
      (by decide) source third_order
    have aux : 40961 ∣ 2^19973120+1 :=
      fixed_mod_dvd (by decide) (by decide)
    exact (collision (c := 3) (s := 5) (r := 40961) good simple
      (by norm_num) (by norm_num) (by norm_num)
      (seeds _ (by decide)) (seeds _ (by decide)) (aux.trans (transfer.trans block))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).elim

end SourceSieve

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  exact SourceSieve.transfer_solution
