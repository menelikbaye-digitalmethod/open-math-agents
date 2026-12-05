import OMAReductions.R_oeis_a219966_R1_H2_R2
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.ChineseRemainder

-- Credit: @csjune
namespace OMA.R_oeis_a219966_R1_H2_R2

private theorem two_choices (n c l r : ℕ) (hc : ¬l ∣ c)
    (ha : ¬l ∣ r) (ha6 : ¬l ∣ r + 6) (hb : ¬l ∣ r + 1) (hb6 : ¬l ∣ (r + 1) + 6) :
    ∃ a : ℕ, (¬l ∣ a) ∧ (¬l ∣ a + 6) ∧ ¬n ≡ c * a [MOD l] := by
  by_cases first : n ≡ c * r [MOD l]
  · refine ⟨r + 1, hb, hb6, ?_⟩
    intro second
    have heq : c * r + 0 ≡ c * r + c [MOD l] := by
      simpa only [Nat.mul_add, Nat.mul_one, Nat.add_zero] using first.symm.trans second
    exact hc (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ heq).symm)
  · exact ⟨r, ha, ha6, first⟩

private theorem local_residue (n l : ℕ) (hl : l.Prime) :
    ∃ a : ℕ, (¬l ∣ a) ∧ (¬l ∣ a + 6) ∧ ¬n ≡ (1 + n % 2) * a [MOD l] := by
  by_cases h2 : l = 2
  · subst l
    refine ⟨1, by decide, by decide, ?_⟩
    simp only [Nat.mul_one, Nat.ModEq]
    omega
  have hlarge : 2 < l := lt_of_le_of_ne hl.two_le (Ne.symm h2)
  have hc : ¬l ∣ 1 + n % 2 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  by_cases h7 : l = 7
  · subst l
    exact two_choices n _ 7 2 hc (by decide) (by decide) (by decide) (by decide)
  have hno2 : ¬l ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hlarge
  have hno7 : ¬l ∣ 7 := fun h => h7 ((Nat.prime_dvd_prime_iff_eq hl (by decide)).mp h)
  have hno8 : ¬l ∣ 2 ^ 3 := fun h => hno2 (hl.dvd_of_dvd_pow h)
  exact two_choices n _ l 1 hc (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) hno7 hno2 hno8

private theorem avoids_of_congruent {x a l : ℕ} (rel : x ≡ a [MOD l])
    (avoids : ¬l ∣ a) : ¬l ∣ x := fun hd => avoids ((rel.dvd_iff (dvd_refl l)).mp hd)

private theorem primes_in_sieve : H1 := by
  classical
  intro n B s hs
  let residues (l : ℕ) := if hp : l.Prime then Classical.choose (local_residue n l hp) else 0
  have good (l : ℕ) (hl : l ∈ s) : (¬l ∣ residues l) ∧ (¬l ∣ residues l + 6) ∧
      ¬n ≡ (1 + n % 2) * residues l [MOD l] := by
    simpa only [residues, dif_pos (hs l hl)] using (Classical.choose_spec (local_residue n l (hs l hl)))
  let z := Nat.chineseRemainderOfFinset residues id s (fun l hl => (hs l hl).ne_zero)
    (fun l hl k hk hne => (Nat.coprime_primes (hs l hl) (hs k hk)).mpr hne)
  let M := ∏ l ∈ s, l
  have hM : 0 < M := Finset.prod_pos fun l hl => (hs l hl).pos
  have cop : z.val.Coprime M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro l hl
    apply Nat.Coprime.symm
    apply (hs l hl).coprime_iff_not_dvd.mpr
    exact avoids_of_congruent (z.property l hl) (good l hl).1
  obtain ⟨q, hB, hq, hz⟩ := Nat.forall_exists_prime_gt_and_modEq B hM.ne' cop
  refine ⟨q, hB, hq, ?_⟩
  intro l hl
  have rel : q ≡ residues l [MOD l] :=
    (Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem id hl) hz).trans (z.property l hl)
  have ok := good l hl
  exact ⟨avoids_of_congruent rel ok.1, avoids_of_congruent (rel.add_right 6) ok.2.1,
    fun heq => ok.2.2 (heq.trans (rel.mul_left _))⟩

/-- For a fixed sieve, primes from a single finite interval above B suffice
for positive representations of every sufficiently large n. -/
theorem uniform_positive_sieve (s : Finset ℕ) (hs : ∀ l ∈ s, Nat.Prime l) (B : ℕ) :
    ∃ Q : ℕ, ∀ n > 3 * Q, ∃ p q : ℕ, B < q ∧ q ≤ Q ∧ q.Prime ∧
      p + (1 + n % 2) * q = n ∧ 0 < p ∧
      ∀ l ∈ s, (¬l ∣ q) ∧ (¬l ∣ q + 6) ∧ ¬l ∣ p := by
  classical
  let D := ∏ l ∈ s, l
  let M := 2 * D
  have hD : 0 < D := Finset.prod_pos fun l hl => (hs l hl).pos
  have hM : 0 < M := Nat.mul_pos (by decide) hD
  choose Q high prime sift using fun r : ℕ => primes_in_sieve r B s hs
  let bound := (Finset.range M).sup Q
  refine ⟨bound, ?_⟩
  intro n hn
  let r := n % M
  let q := Q r
  have qle : q ≤ bound := Finset.le_sup (f := Q) (Finset.mem_range.mpr (Nat.mod_lt n hM))
  have hq : 3 * q < n := by omega
  have congr : r ≡ n [MOD M] := Nat.mod_modEq n M
  have parity : r % 2 = n % 2 := Nat.ModEq.of_dvd (dvd_mul_right 2 D) congr
  let t := (1 + n % 2) * q
  have small : t ≤ 2 * q := Nat.mul_le_mul_right q (by omega)
  let p := n - t
  have eq : p + t = n := by dsimp [p]; omega
  refine ⟨p, q, high r, qle, prime r, eq, by omega, ?_⟩
  intro l hl
  have ok := sift r l hl
  refine ⟨ok.1, ok.2.1, ?_⟩
  intro hd
  have hlD : l ∣ D := Finset.dvd_prod_of_mem id hl
  have rel : r ≡ n [MOD l] := Nat.ModEq.of_dvd (hlD.trans (dvd_mul_left D 2)) congr
  have nt : n ≡ t [MOD l] := by
    simpa only [eq, Nat.zero_add] using ((Nat.modEq_zero_iff_dvd.mpr hd).add_right t)
  apply ok.2.2
  simpa only [parity] using rel.trans nt

end OMA.R_oeis_a219966_R1_H2_R2

theorem OMA.solution : OMA.R_oeis_a219966_R1_H2_R2.H1 :=
  OMA.R_oeis_a219966_R1_H2_R2.primes_in_sieve
