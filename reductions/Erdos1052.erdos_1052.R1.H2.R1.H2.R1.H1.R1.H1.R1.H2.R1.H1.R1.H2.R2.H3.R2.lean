import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2
import Mathlib.Tactic.NormNum.Prime

/- The split in PR 48701 is by donors. Here the two cases are the 2-adic valuations
   of the exponent, with consequences of the factors of 2^16+1, 2^64+1, and 2^4096+1. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    padicValNat 2 n % 8192 ≠ 4096 →
    (∀ t : ℕ, t.Prime → 63472<t → t<117804 → t%3=2 → ¬t∣n) →
    padicValNat 2 n % 128 = 64 → 274177 ∣ n → (137089∈S ∨ 274177∈S) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    let classified := fun q : ℕ => window q ∧ 50000 < q ∧ ∃ z ∈ S, z ≤ 63472 ∧
      ((q+1 = 2*z ∧ z%3 = 1) ∨ (q+1 = 4*z ∧ z%3 = 2) ∨
       (q+3 = 4*z ∧ z%3 = 1 ∧ extra (2*z-1)))
    (∃ a b, classified a ∧ classified b ∧ a<b ∧ 100000 ≤ b ∧
      ∀ c, window c → c=a ∨ c=b) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    padicValNat 2 n % 8192 ≠ 4096 →
    (∀ t : ℕ, t.Prime → 63472<t → t<117804 → t%3=2 → ¬t∣n) →
    128 ∣ padicValNat 2 n →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    let classified := fun q : ℕ => window q ∧ 50000 < q ∧ ∃ z ∈ S, z ≤ 63472 ∧
      ((q+1 = 2*z ∧ z%3 = 1) ∨ (q+1 = 4*z ∧ z%3 = 2) ∨
       (q+3 = 4*z ∧ z%3 = 1 ∧ extra (2*z-1)))
    (∃ a b, classified a ∧ classified b ∧ a<b ∧ 100000 ≤ b ∧
      ∀ c, window c → c=a ∨ c=b) →
    padicValNat 2 n ≤ A

namespace FermatBlocks

theorem odd_block_residue {p b : ℕ} (hp : 1 < p)
    (hb : 2^b % p = p-1) (hc : 2^(2*b) % p = 1) (k : ℕ) :
    2^((2*b)*k+b) % p = p-1 := by
  induction k with
  | zero => simpa using hb
  | succ k ih =>
    have ex : (2*b)*(k+1)+b = ((2*b)*k+b)+(2*b) := by ring
    rw [ex, pow_add, Nat.mul_mod, ih, hc, Nat.mul_one]
    exact Nat.mod_eq_of_lt (by omega)

theorem exclude_odd_block {a n b p : ℕ} (hp : 1 < p) (hc : Nat.Coprime p 2)
    (hb : 2^b % p = p-1) (hperiod : 2^(2*b) % p = 1)
    (seed : 2^a+1 ∣ 2*n) (absent : ¬p∣n) (k : ℕ) :
    a ≠ (2*b)*k+b := by
  intro ha
  have hr : 2^a%p=p-1 := ha ▸ odd_block_residue hp hb hperiod k
  have hd : p ∣ 2^a+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hr, Nat.mod_eq_of_lt hp, Nat.sub_add_cancel (by omega : 1 ≤ p), Nat.mod_self]
  exact absent (hc.dvd_of_dvd_mul_left (hd.trans seed))

theorem divisible_64 {a n : ℕ} (seed : 2^a+1 ∣ 2*n) (h16 : 16 ∣ a)
    (h32 : a % 64 ≠ 32) (absent : ¬65537∣n) : 64 ∣ a := by
  by_contra bad
  have ex : a = (2*16)*(a/32)+16 := by omega
  exact exclude_odd_block (by decide : 1 < 65537) (by decide)
    (by decide +kernel : 2^16 % 65537 = 65537-1) (by decide +kernel) seed absent (a/32) ex

theorem exclude_4096_mod_8192 {a n : ℕ} (seed : 2^a+1 ∣ 2*n)
    (absent : ¬114689∣n) : a%8192≠4096 := by
  intro eq
  have ex : a = (2*4096)*(a/8192)+4096 := by omega
  exact exclude_odd_block (by decide : 1 < 114689) (by decide)
    (by decide +kernel : 2^4096 % 114689 = 114689-1) (by decide +kernel) seed absent (a/8192) ex

end FermatBlocks

namespace ThinDonor

theorem budget {S T : Finset ℕ} (hthin : ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000)
    (hT : T ⊆ S) : ∏ z ∈ T, (1+5/(z:ℚ)) ≤ 5001/5000 := by
  refine le_trans (Finset.prod_le_prod_of_subset_of_one_le hT (fun z _ => by positivity) ?_) hthin
  intro z _ _
  have h : (0:ℚ) ≤ 5 / (z:ℚ) := by positivity
  linarith

theorem weight {z B : ℕ} (hz : 0 < z) (hB : z ≤ B) :
    1+5/(B:ℚ) ≤ 1+5/(z:ℚ) := by
  have hz' : (0:ℚ) < z := by exact_mod_cast hz
  exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) hz' (by exact_mod_cast hB)) _

theorem single {S : Finset ℕ} {x t : ℕ}
    (thin : ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000)
    (floorS : ∀ z ∈ S, 25000 ≤ z)
    (hx : x ∈ S) (ht : t ∈ S) (hb : x ≤ 31736) (hxt : x ≠ t) : 117804 ≤ t := by
  by_contra! h
  have bt : t ≤ 117803 := by omega
  have px : 0 < x := lt_of_lt_of_le (by decide : 0 < 25000) (floorS x hx)
  have pt : 0 < t := lt_of_lt_of_le (by decide : 0 < 25000) (floorS t ht)
  have cap := budget thin (T := {x,t}) (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr ht))
  rw [Finset.prod_pair hxt] at cap
  have w := mul_le_mul (weight px hb) (weight pt bt) (by positivity) (by positivity)
  have bad := le_trans w cap
  norm_num at bad

theorem double {S : Finset ℕ} {x y t : ℕ}
    (thin : ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000)
    (floorS : ∀ z ∈ S, 25000 ≤ z)
    (hx : x ∈ S) (hy : y ∈ S) (ht : t ∈ S)
    (hb1 : x ≤ 63472) (hb2 : y ≤ 63472) (hxy : x ≠ y)
    (hxt : x ≠ t) (hyt : y ≠ t) : 117804 ≤ t := by
  by_contra! h
  have bt : t ≤ 117803 := by omega
  have pos {z} (hz : z ∈ S) : 0 < z := lt_of_lt_of_le (by decide : 0 < 25000) (floorS z hz)
  have cap := budget thin (T := {x,y,t})
    (Finset.insert_subset hx (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr ht)))
  rw [Finset.prod_insert (by simp [hxy,hxt]), Finset.prod_pair hyt] at cap
  have wyt := mul_le_mul (weight (pos hy) hb2) (weight (pos ht) bt) (by positivity) (by positivity)
  have w := mul_le_mul (weight (pos hx) hb1) wyt (by positivity) (by positivity)
  have bad := le_trans w cap
  norm_num at bad

end ThinDonor

-- uses note #227332
theorem shared_window_donor {a b z : ℕ} (hab : a < b)
    (ha : (a+1=2*z ∧ z%3=1) ∨ (a+1=4*z ∧ z%3=2) ∨ (a+3=4*z ∧ z%3=1))
    (hb : (b+1=2*z ∧ z%3=1) ∨ (b+1=4*z ∧ z%3=2) ∨ (b+3=4*z ∧ z%3=1))
    (hz : 25000 ≤ z) (hi : b < 126943) (lo : 100000 ≤ b) :
    a+1=2*z ∧ b=2*a-1 ∧ 25001≤z ∧ z≤31736 ∧ z%3=1 := by omega

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2.H3 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn hns S hS hsz hcap h4 h3 h5 h7 h19 hsup h16 h32 h31 h223 h607 h3967 h48 hthin hge h8191 h79 h163 h194 hexc
  let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q^2 ∣ n
  let window := fun q : ℕ => extra q ∧ q < 126943
  let shape := fun q z : ℕ =>
    (q+1=2*z ∧ z%3=1) ∨ (q+1=4*z ∧ z%3=2) ∨ (q+3=4*z ∧ z%3=1 ∧ extra (2*z-1))
  change (∃ a b, (window a ∧ 50000<a ∧ ∃ z∈S, z≤63472 ∧ shape a z) ∧
    (window b ∧ 50000<b ∧ ∃ z∈S, z≤63472 ∧ shape b z) ∧ a<b ∧ 100000≤b ∧
    (∀ c, window c → c=a ∨ c=b)) → _
  intro originalPair
  have pairCopy := originalPair
  obtain ⟨a,b,⟨wa,alf,x,hx,xb,xa⟩,⟨wb,blf,y,hy,yb,yba⟩,ab,blo,allw⟩ := pairCopy
  have ahi := wa.2
  have bhi := wb.2
  have xlo := hge x hx
  have ylo := hge y hy
  have xs : (a+1=2*x ∧ x%3=1) ∨ (a+1=4*x ∧ x%3=2) ∨ (a+3=4*x ∧ x%3=1) := by
    rcases xa with h|h|⟨h,r,_⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h,r⟩)
  have ys : (b+1=2*y ∧ y%3=1) ∨ (b+1=4*y ∧ y%3=2) ∨ (b+3=4*y ∧ y%3=1) := by
    rcases yba with h|h|⟨h,r,_⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h,r⟩)
  have am : a%3=1 := by clear * - xs; omega
  have bm : b%3=1 := by clear * - ys; omega
  have hm2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  have hn2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hm2,hn.2.ne'⟩
  have seed : 2^padicValNat 2 n+1 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
    have h := Finset.dvd_prod_of_mem (fun p => 1 + p^n.factorization p) hn2
    simpa only [Nat.factorization_def n Nat.prime_two, add_comm] using h
  have cutoff (t : ℕ) (ht : t∈S) (hxt : t≠x) (hyt : t≠y) : 117804 ≤ t := by
    by_cases eq : x=y
    · subst y
      have donor := shared_window_donor ab xs ys xlo bhi blo
      exact ThinDonor.single hthin hge hx ht donor.2.2.2.1 hxt.symm
    · exact ThinDonor.double hthin hge hx hy ht xb yb eq hxt.symm hyt.symm
  have absent (t : ℕ) (tp : t.Prime) (tl : 63472<t) (th : t<117804) (tm : t%3=2) : ¬t ∣ n := by
    intro td
    have nt : t∉S := by
      intro ht
      exact (Nat.not_le.mpr th) (cutoff t ht (ne_of_gt (lt_of_le_of_lt xb tl)) (ne_of_gt (lt_of_le_of_lt yb tl)))
    have sq : ¬t^2∣n := fun h => nt ((hS t).mpr ⟨tp,by clear * - tl; omega,h⟩)
    have tw : window t := ⟨⟨by clear * - tl; omega,tp,td,sq⟩,by clear * - th; omega⟩
    rcases allw t tw with eq|eq
    · clear * - eq tm am; omega
    · clear * - eq tm bm; omega
  have h64 := FermatBlocks.divisible_64 seed h16 h32 (absent 65537 (by norm_num) (by decide) (by decide) (by decide))
  have h8192 := FermatBlocks.exclude_4096_mod_8192 seed (absent 114689 (by norm_num) (by decide) (by decide) (by decide))
  specialize hA n hn hns S hS hsz hcap h4 h3 h5 h7 h19 hsup h16 h32 h31 h223 h607 h3967 h48 hthin hge h8191 h79 h163 h194 hexc h8192 absent
  specialize hB n hn hns S hS hsz hcap h4 h3 h5 h7 h19 hsup h16 h32 h31 h223 h607 h3967 h48 hthin hge h8191 h79 h163 h194 hexc h8192 absent
  by_cases high : 128 ∣ padicValNat 2 n
  · exact (hB high originalPair).trans (le_max_right _ _)
  · have res : padicValNat 2 n % 128 = 64 := by clear * - high h64; omega
    have big : 274177 ∣ n := by
      by_contra no
      have ex : padicValNat 2 n = (2*64)*(padicValNat 2 n/128)+64 := by clear * - res; omega
      exact FermatBlocks.exclude_odd_block (by decide : 1<274177) (by decide)
        (by decide +kernel : 2^64 % 274177 = 274177-1) (by decide +kernel) seed no _ ex
    have child (p q : ℕ) (cp : Nat.Coprime p 2) (hq : q.Prime)
        (q2 : q ≠ 2) (qd : q ∣ n) (qs : q ∉ S) (pd : p ∣ q+1) : p ∣ n := by
      have qmem := Nat.mem_primeFactors.mpr ⟨hq,qd,hn.2.ne'⟩
      have pos := hq.factorization_pos_of_dvd hn.2.ne' qd
      have top : ¬ 2 ≤ n.factorization q :=
        fun he => qs ((hS q).mpr ⟨hq,q2,(hq.pow_dvd_iff_le_factorization hn.2.ne').mpr he⟩)
      have eq : n.factorization q = 1 := by clear * - pos top; omega
      have qfac := Finset.dvd_prod_of_mem (fun t => 1 + t^n.factorization t) qmem
      rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn] at qfac
      have d : q+1 ∣ 2*n := by simpa only [eq,pow_one,add_comm] using qfac
      exact cp.dvd_of_dvd_mul_left (pd.trans d)
    have repeatPrime : 137089∈S ∨ 274177∈S := by
      by_cases mem : 274177 ∈ S
      · exact Or.inr mem
      · have next := child 137089 274177 (by decide) (by norm_num) (by decide) big mem (by decide)
        by_contra! neither
        have small := child 13709 137089 (by decide) (by norm_num) (by decide) next neither.1 (by decide)
        have pn : Nat.Prime 13709 := by norm_num
        have noSq : ¬ 13709^2 ∣ n := by
          intro h
          have f := hge 13709 ((hS 13709).mpr ⟨pn,by decide,h⟩)
          clear * - f; omega
        have excl := hexc 13709 pn small noSq (by decide)
        clear * - excl; omega
    exact (hA res big repeatPrime originalPair).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R2
