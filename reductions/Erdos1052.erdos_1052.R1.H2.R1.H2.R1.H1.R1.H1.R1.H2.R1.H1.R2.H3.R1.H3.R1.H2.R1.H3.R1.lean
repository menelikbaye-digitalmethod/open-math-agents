import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1

/-!
Sharpen the ninth phase at the repeated prime 166303. The layer at 256
forces the ordinary prime 65886721, whose successor is divisible by 11.
Other layers force ordinary primes with a forbidden successor as well.
H1 isolates a finite counting argument for the sizes of ordinary suppliers.
H2 retains the successor-break question with a supplier at least eight
times the square of the repeated prime, and the stronger multiplicity bound.

The setup and previous square-size supplier bound are due to
RGerhardt-Pressmind, Seventeen16381NineSupplierMass (commit bd0b1ece).
The exponent exclusions and the stronger counting threshold here are new.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1
open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.Erdos1052H2H1R2

def H1 : Prop :=
  let P:ℕ:=59649589127497217
  let Q:ℕ:=5704689200685129054721
  let Z:ℕ:=166303
  let F:Finset ℕ:={3,5,7,19,31,223,607,3967,8191}
  ∀ (n : ℕ) (S : Finset ℕ),
    let U:=n.primeFactors.filter (fun r=>r∉({2,P,Q,Z,201891841}:Finset ℕ))
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → S=insert Z {P,Q} →
    (∏p∈(n.primeFactors.erase 2\S)\F,(1+(p:ℚ))/p)≤4398379319617/4398046511104 →
    511≤∑r∈U,(r+1).factorization Z →
    ∃r∈U,Z∣r+1 ∧ 8*Z^2≤r+1

def H2 : Prop :=
  let P:ℕ:=59649589127497217
  let Q:ℕ:=5704689200685129054721
  let v:=padicValNat 2
  let F:Finset ℕ:={3,5,7,19,31,223,607,3967,8191}
  ∃g:ℕ,∀n:ℕ,let z:ℕ:=166303
    let e:=n.factorization
    let a:=v n
    let S:Finset ℕ:=insert z {P,Q}
    let W:=∏p∈(n.primeFactors.erase 2\S)\F,(1+(p:ℚ))/p
    let l:=(((n.primeFactors.erase 2).erase 3).filter (fun p=>e p=1)).sort (·≤·)
    let A:=Q^(e Q)+1
    let U:=n.primeFactors.filter (fun r=>r∉({2,P,Q,166303,201891841}:Finset ℕ))
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    (∀p∈S,25000≤p ∧ S.card+3≤p) → (∀p∈F,p∣n) → a%256=128 →
    (∏p∈S,((p:ℚ)+1)/((p:ℚ)-2-S.card))≤2101/2097 →
    (∀p:ℕ,p.Prime → p≠2 → p∣n → e p=1 → p<50000 → p∈insert 16381 F) → 16381∣n →
    (∑b∈S.filter (fun b=>16≤v (e b)),((e b)/2^v (e b)).divisors.card)+46≤a →
    (∀d∈({3,5,7,11,13,19,29,53,59,61,67,73,79,83,89,97,101,109,137,149,151,163,197,211,223,229}:Finset ℕ),¬d∣a/128) → (a=128 ∨ 2176≤a) → 4096∣e Q →
    (1000075670/1000000000≤W ∧ W≤4398379319617/4398046511104 ∧
     (∏p∈S,(1+5/(p:ℚ)))≤5001/5000 ∧ 16∣e P ∧ e P%128≠64 ∧ e P%256≠128 ∧ ¬19423∣n) →
    v (e P)=9 → (512∣e 166303 ∧ 201891841∈n.primeFactors ∧ e 201891841=1 ∧
    (∑r∈U,(r+1).factorization 166303)+1=e 166303 ∧
    511≤∑r∈U,(r+1).factorization 166303 ∧
    (∀ d∈({2048,4096,32768,131072}:Finset ℕ),e 166303 % (2*d)≠d) ∧
    ∃r∈U,166303∣r+1 ∧ 8*166303^2≤r+1) → (∀r∈S,¬r∣A) → Nat.Coprime (2^a+1) A → ((l.zip l.tail).filter (fun t=>decide (t.1≠(t.2+1)/2^(v (t.2+1))))).length≤g

set_option maxRecDepth 8192 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1.H3 := by
  intro capacity residual
  obtain ⟨g,tail⟩ := residual
  refine ⟨g,?_⟩
  intro n
  dsimp only
  intro hn hs big full ph budget low d163 tune excl range q4096 mass nine alloc sep cop
  let P : ℕ := 59649589127497217
  let Q : ℕ := 5704689200685129054721
  let S : Finset ℕ := {166303,P,Q}
  let U := n.primeFactors.filter (fun r=>r∉({2,P,Q,166303,201891841}:Finset ℕ))
  change ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n at hs
  rcases alloc with ⟨old,km,ke,eqn,_,_⟩
  change (∑ r∈U,(r+1).factorization 166303)+1=n.factorization 166303 at eqn
  have zmem : 166303∈S := by simp [S]
  have zp := ((hs _).mp zmem).1
  have zd := (dvd_pow_self 166303 (by decide : 2≠0)).trans ((hs _).mp zmem).2.2
  have simple {p : ℕ} (hp : p.Prime) (h2 : p≠2) (d : p∣n) (out : p∉S) :
      n.factorization p=1 := by
    have h := hp.factorization_pos_of_dvd hn.2.ne' d
    have hsq : ¬p^2∣n := fun t => out ((hs _).mpr ⟨hp,h2,t⟩)
    rw [hp.pow_dvd_iff_le_factorization hn.2.ne'] at hsq
    clear * - h hsq
    omega
  have block {b c d : ℕ} (bp : b.Prime) (b2 : b≠2) (bs : b∉S)
      (bc : b∣166303^d+1) (cp : c.Prime) (c2 : c≠2) (cs : c∉S)
      (cd : c∣b+1) (cl : c<50000)
      (notLow : c∉({16381,3,5,7,19,31,223,607,3967,8191}:Finset ℕ)) :
      n.factorization 166303 % (2*d) ≠ d := by
    intro phase
    have bd := component_dvd hn zp zd bp b2 (lift_odd_dvd phase bc)
    have e := simple bp b2 bd bs
    have dc := component_dvd hn bp bd cp c2 (by simpa only [e,pow_one] using cd)
    exact notLow (low c cp c2 dc (simple cp c2 dc cs) cl)
  have t256 : 65886721 ∣ 166303^256+1 := dvd_pow_add_one_bits (by decide) [true,false,false,false,false,false,false,false,false] (by decide) (by decide)
  have x256 := block (b:=65886721) (c:=11) (d:=256) (by norm_num) (by decide) (by decide) t256 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  have t2048 : 67280897 ∣ 166303^2048+1 := dvd_pow_add_one_bits (by decide) [true,false,false,false,false,false,false,false,false,false,false,false] (by decide) (by decide)
  have x2048 := block (b:=67280897) (c:=521) (d:=2048) (by norm_num) (by decide) (by decide) t2048 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  have t4096 : 12493398017 ∣ 166303^4096+1 := dvd_pow_add_one_bits (by decide) [true,false,false,false,false,false,false,false,false,false,false,false,false] (by decide) (by decide)
  have x4096 := block (b:=12493398017) (c:=8609) (d:=4096) (by norm_num) (by decide) (by decide) t4096 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  have t32768 : 65537 ∣ 166303^32768+1 := dvd_pow_add_one_bits (by decide) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] (by decide) (by decide)
  have x32768 := block (b:=65537) (c:=11) (d:=32768) (by norm_num) (by decide) (by decide) t32768 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  have t131072 : 4553441281 ∣ 166303^131072+1 := dvd_pow_add_one_bits (by decide) [true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false] (by decide) (by decide)
  have x131072 := block (b:=4553441281) (c:=13) (d:=131072) (by norm_num) (by decide) (by decide) t131072 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  have cut : 512∣n.factorization 166303 := by clear * - old x256; omega
  have pos := zp.factorization_pos_of_dvd hn.2.ne' zd
  have lb : 511≤∑r∈U,(r+1).factorization 166303 := by clear * - cut pos eqn; omega
  have layers : ∀ d∈({2048,4096,32768,131072}:Finset ℕ), n.factorization 166303 % (2*d)≠d := by
    intro d m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact x2048
    · exact x4096
    · exact x32768
    · exact x131072
  have large := capacity n S hn hs rfl mass.2.1 lb
  exact tail n hn hs big full ph budget low d163 tune excl range q4096 mass nine
    ⟨cut,km,ke,eqn,lb,layers,large⟩ sep cop

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1
