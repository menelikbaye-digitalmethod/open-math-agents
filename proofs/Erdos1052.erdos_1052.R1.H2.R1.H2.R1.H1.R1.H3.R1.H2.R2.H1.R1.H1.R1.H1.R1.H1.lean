import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib.Tactic

/-! Exclude the valuation-four case at 4673 by forcing five distinct repeated primes.
The parent reduction supplies ufac and layer; the prime-residue lemma is from the merged R1.H2.R1 reduction. -/
open Finset
open scoped Classical

private theorem repeat_of_residue {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (large : ∀ q ∈ S, 128 ≤ q) (five : 5 ∣ n) (hp : p.Prime) (hd : p ∣ n)
    (h2 : p ≠ 2) (h5 : p ≠ 5) (hm : p % 3 = 2) : p ∈ S := by
  by_contra notMem
  have nz := hn.2.ne'
  have simple {r : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (rd : r ∣ n) (rm : r ∉ S) :
      n.factorization r = 1 := by
    have hsq : ¬r^2 ∣ n := fun h => rm ((hs r).mpr ⟨rp,r2,h⟩)
    rw [rp.pow_dvd_iff_le_factorization nz] at hsq
    have pos := rp.factorization_pos_of_dvd nz rd
    clear * - hsq pos; omega
  have ep := simple hp h2 hd notMem
  have e5 := simple (by decide : Nat.Prime 5) (by decide) five (fun h => by have := large 5 h; omega)
  have sub : ({p,5} : Finset ℕ) ⊆ n.primeFactors := by
    intro q h
    rcases mem_insert.mp h with rfl | h
    · exact Nat.mem_primeFactors.mpr ⟨hp,hd,nz⟩
    · obtain rfl := mem_singleton.mp h
      exact Nat.mem_primeFactors.mpr ⟨by decide,five,nz⟩
  have bal := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1+q^n.factorization q) sub
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at bal
  simp [h5,ep,e5] at bal
  have d3 : 3 ∣ 1+p := by clear * - hm; omega
  have d9 : 3^2 ∣ 2*n := (show 3*3 ∣ (1+p)*6 from Nat.mul_dvd_mul d3 (by decide)).trans bal
  have mem3 := (hs 3).mpr ⟨by decide,by decide,(show (3^2).Coprime 2 by decide).dvd_of_dvd_mul_left d9⟩
  have := large 3 mem3
  omega

private theorem three_factors {S : Finset ℕ} (h5 : 5 ≤ S.card)
    (hs : ∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p)
    (h1 : 4673 ∈ S) (h2 : 65537 ∈ S) (h3 : 77249 ∈ S)
    (budget : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) : False := by
  let D : Finset ℕ := {4673,65537,77249}
  let f : ℕ → ℚ := fun z => (z+1)/((z:ℚ)-2-(S.card:ℚ))
  let g : ℕ → ℚ := fun z => (z+1)/((z:ℚ)-7)
  have ds : D ⊆ S := by
    intro z hz
    simp [D] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  have denom {z : ℕ} (hz : z∈S) : 0 < (z:ℚ)-2-(S.card:ℚ) := by
    have h : (S.card:ℚ)+3 ≤ (z:ℚ) := by exact_mod_cast (hs z hz).2
    linarith
  have one {z : ℕ} (hz : z∈S) : 1 ≤ f z := by
    apply (le_div_iff₀ (denom hz)).mpr
    have : (0:ℚ) ≤ S.card := by positivity
    linarith
  have gpos {z : ℕ} (hz : z∈D) : 0 ≤ g z := by
    have big : (128:ℚ) ≤ z := by exact_mod_cast (hs _ (ds hz)).1
    exact div_nonneg (by positivity) (by linarith)
  have mono {z : ℕ} (hz : z∈D) : g z ≤ f z := by
    have hk : (5:ℚ) ≤ S.card := by exact_mod_cast h5
    exact div_le_div_of_nonneg_left (by positivity) (denom (ds hz)) (by linarith)
  have lo := Finset.prod_le_prod (s := D) (f := g) (g := f) (fun z hz => gpos hz) (fun z hz => mono hz)
  have hi := Finset.prod_le_prod_of_subset_of_one_le (f := f) ds (fun z hz => (one (ds hz)).trans' (by norm_num)) (fun z hz _ => one hz)
  have bad := lo.trans (hi.trans budget)
  norm_num [D,g] at bad
private theorem seed_five {S : Finset ℕ} {n : ℕ}
    (hA : 2^1168+1 ∣ 2*n) (hB : 4673^16+1 ∣ 2*n)
    (rep : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p%3=2 → p ∣ 2*n → p∈S)
    (s1 : 4673 ∈ S) (s2 : 65537 ∈ S) : 77249 ∈ S ∧ 5 ≤ S.card := by
  let A : ℕ := 13090390346982231758749860233949312330579454071225367326406537338896211698079997813897942694547990640569476046819200775744403639024131604786375833719094353732934343368534821633053373661068261962814945778025004887038233572042324058783833961586058246709614978050022251027474387424146769304217563108772561774334617414810482154107538670662497861057
  let B : ℕ := 334664490896836366182211393559158342854036567476450369
  have ae : 2^1168+1 = (4673*65537)*A := by rw [show 1168=16*73 by decide,pow_mul]; decide
  have be : 4673^16+1 = (2*77249)*B := by decide
  have an : A ∣ 2*n := (ae ▸ dvd_mul_left A (4673*65537)).trans hA
  have bn : B ∣ 2*n := (be ▸ dvd_mul_left B (2*77249)).trans hB
  have sm : 77249 ∈ S := rep 77249 (by norm_num) (by decide) (by decide) (by decide)
    ((show 77249 ∣ 4673^16+1 by decide).trans hB)
  obtain ⟨p,pp,pa,pm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 A (by decide)
  obtain ⟨q,qp,qb,qm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 B (by decide)
  have np {r : ℕ} (h : ¬ r ∣ A) : p ≠ r := fun he => h (he ▸ pa)
  have nq {r : ℕ} (h : ¬ r ∣ B) : q ≠ r := fun he => h (he ▸ qb)
  have ps := rep p pp (np (by decide)) (np (by decide)) pm (pa.trans an)
  have qs := rep q qp (nq (by decide)) (nq (by decide)) qm (qb.trans bn)
  have pq : p ≠ q := by
    rintro rfl
    have d := Nat.dvd_gcd pa qb
    rw [show A.gcd B = 1 by decide] at d
    exact pp.not_dvd_one d
  let M : Finset ℕ := {p,q,4673,65537,77249}
  have ms : M ⊆ S := by
    intro z hz
    simp only [M,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;> assumption
  have sz : M.card=5 := by
    have a1 : p≠4673 := np (by decide)
    have a2 : p≠65537 := np (by decide)
    have a3 : p≠77249 := np (by decide)
    have b1 : q≠4673 := nq (by decide)
    have b2 : q≠65537 := nq (by decide)
    have b3 : q≠77249 := nq (by decide)
    simp [M,pq,a1,a2,a3,b1,b2,b3]
  exact ⟨sm,sz ▸ card_le_card ms⟩
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ S hs hbig budget _ _ h5 _ _ _ h16 _ _ _ _ _ _ _ _ _ _ phase h65537 _ _ h80 s4673 _ d73 _ ephase
  exfalso
  have dtwo : 2 ∣ n := by
    apply Nat.dvd_of_factorization_pos
    rw [Nat.factorization_def n Nat.prime_two]
    clear * - h80; omega
  have src := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.ufac hn Nat.prime_two dtwo
  rw [Nat.factorization_def n Nat.prime_two] at src
  obtain ⟨w,hw⟩ := (show Nat.Coprime 16 73 by decide).mul_dvd_of_dvd_of_dvd h16 d73
  change padicValNat 2 n=1168*w at hw
  have oddw : Odd w := by
    by_contra he
    obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp he
    clear * - hk hw phase; omega
  have Adiv : 2^1168+1 ∣ 2*n := by
    apply dvd_trans _ src
    rw [hw,pow_mul]
    simpa using oddw.nat_add_dvd_pow_add_pow ((2:ℕ)^1168) 1
  have dn : 4673 ∣ n := (dvd_pow_self 4673 (by decide : 2≠0)).trans ((hs _).mp s4673).2.2
  have Bdiv := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.layer (z:=4673) (d:=16) ephase).trans
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1.ufac hn ((hs _).mp s4673).1 dn)
  have s65537 := (hs 65537).mpr ⟨by norm_num,by decide,h65537⟩
  have rep (p : ℕ) (pp : p.Prime) (p2 : p≠2) (p5 : p≠5) (pm : p%3=2) (d : p ∣ 2*n) : p∈S :=
    repeat_of_residue hn hs (fun z hz => (hbig z hz).1) h5 pp
      (((Nat.coprime_primes pp Nat.prime_two).mpr p2).dvd_of_dvd_mul_left d) p2 p5 pm
  obtain ⟨s77249,cs⟩ := seed_five Adiv Bdiv rep s4673 s65537
  exact three_factors cs hbig s4673 s65537 s77249 budget