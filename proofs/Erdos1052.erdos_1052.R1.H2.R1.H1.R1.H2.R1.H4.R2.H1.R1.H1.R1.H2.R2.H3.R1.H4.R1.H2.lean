import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1_H4_R1

/-! Exact exclusions and additive congruences for the 607 companion prime source. -/

/- Dyadic and odd-coindex obstructions in the ordinary 607 companion. -/
namespace OMA.Weight257High607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3)

def records : Finset (ℕ×ℕ) :=
  {(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)}

abbrev Companion (j e : ℕ) (V : Finset ℕ) (w : ℕ×ℕ) : Prop :=
    (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1)) =
      2^((257^j).log2+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r)

abbrev Admissible (V : Finset ℕ) := ∀r∈V,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1

theorem lift_prime {j e p : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w)
    (pp : p.Prime) (off : ¬p∣2*257*4196191)
    (dv : p∣(257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))) : p∈V := by
  have gr : 4196191/w.2∣4196191 := by
    have h : ∀w∈records,4196191/w.2∣4196191 := by decide +kernel
    exact h w wr
  rw [eq] at dv
  rcases (pp.dvd_mul).mp dv with dv|dp
  · rcases (pp.dvd_mul).mp dv with dv|dg
    · rcases (pp.dvd_mul).mp dv with db|dz
      · exact (off ((pp.dvd_of_dvd_pow db).trans (by decide : 2∣2*257*4196191))).elim
      · exact (off ((pp.dvd_of_dvd_pow dz).trans (by decide : 257∣2*257*4196191))).elim
    · exact (off ((dg.trans gr).trans (by decide : 4196191∣2*257*4196191))).elim
  · obtain ⟨r,mem,dr⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp dp
    exact (Nat.prime_dvd_prime_iff_eq pp (ok r mem).2.1).mp dr ▸ mem

theorem lift_seed {j e p : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w)
    (pp : p.Prime) (off : ¬p∣2*257*4196191) (dv : p∣257^e+1) : p∈V :=
  lift_prime ok wr eq pp off ((dv.mul_right _).mul_right _)

theorem lift_child {j e p c : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w)
    (cp : c.Prime) (off : ¬c∣2*257*4196191) (pm : p∈V) (dv : c∣p+1) : c∈V :=
  lift_prime ok wr eq cp off ((dv.trans (dvd_prod_of_mem (fun x=>x+1) pm)).mul_left _)

theorem no_bad_divisor {j e q : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w)
    (cop : q.Coprime (2*257*4196191)) (rem : q%3=2) : ¬q∣257^e+1 := by
  intro dv
  obtain ⟨p,pp,pq,h3⟩ := exists_prime_mod3 q rem
  have off := pp.coprime_iff_not_dvd.mp (cop.coprime_dvd_left pq)
  have m := lift_seed ok wr eq pp off (pq.trans dv)
  exact (ok p m).2.2.1 (by omega)

def squares (b q : ℕ) : ℕ → ℕ
  | 0 => b%q
  | k+1 => let x := squares b q k; (x*x)%q

theorem squares_eq (b q k : ℕ) : b^(2^k)%q=squares b q k := by
  induction k with
  | zero => simp [squares]
  | succ k ih =>
    rw [pow_succ 2,pow_mul,pow_two,Nat.mul_mod,ih]
    rfl

theorem witness {t m q : ℕ} (h : (squares (257^m) q t + 1)%q=0) :
    q∣257^(2^t*m)+1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.mul_comm (2^t) m,pow_mul,←Nat.mod_add_mod,squares_eq]
  exact h

theorem witness_for {b t m q : ℕ} (h : (squares (b^m) q t + 1)%q=0) :
    q∣b^(2^t*m)+1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.mul_comm (2^t) m,pow_mul,←Nat.mod_add_mod,squares_eq]
  exact h

theorem lift_index {b e q : ℕ} (dv : b∣e) (hit : q∣257^b+1)
    (reject : ¬q∣257^e+1) : 2*b∣e := by
  obtain ⟨k,hk⟩ := dv
  rcases Nat.even_or_odd k with ev|od
  · obtain ⟨s,hs⟩ := ev
    exact ⟨s,by rw [hk,hs]; ring⟩
  · apply (reject _).elim
    rw [hk,pow_mul]
    exact hit.trans (by simpa using od.nat_add_dvd_pow_add_pow (257^b) 1)

theorem seed_order {b e q t : ℕ} (qp : q.Prime) (big : 2<q)
    (phase : 2^t∣e) (divides : q∣b^e+1) : 2^(t+1)∣q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  let : Fact (2<q) := ⟨big⟩
  obtain ⟨k,hk⟩ := phase
  let x := (b : ZMod q)^k
  have z := (ZMod.natCast_eq_zero_iff (b^e+1) q).mpr divides
  rw [hk,Nat.mul_comm (2^t) k,pow_mul] at z
  push_cast at z
  have half : x^(2^t)=-1 := eq_neg_of_add_eq_zero_left z
  have whole : x^(2^(t+1))=1 := by rw [pow_succ 2,pow_mul,half]; norm_num
  have xpos : x≠0 := by
    intro zx
    rw [zx,zero_pow (by positivity : (2:ℕ)^t≠0)] at half
    exact (neg_ne_zero.mpr one_ne_zero) half.symm
  obtain ⟨l,le,ord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one whole)
  have endp : l=t+1 := by
    by_contra ne
    have low : l≤t := by omega
    have dv : orderOf x∣2^t := ord ▸ pow_dvd_pow 2 low
    exact ZMod.neg_one_ne_one (half.symm.trans (orderOf_dvd_iff_pow_eq_one.mp dv))
  rw [endp] at ord
  rw [←ord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one xpos)


/- The modular hit itself proves primality when its odd modulus falls below
the square of the smallest possible prime factor. -/
theorem prime_of_short_hit {b q t m : ℕ} (two : 2≤q) (odd : ¬2∣q)
    (short : q<(2^(t+1)+1)^2) (hit : q∣b^(2^t*m)+1) : q.Prime := by
  by_contra np
  have prime := Nat.minFac_prime (show q≠1 by omega)
  have div := Nat.minFac_dvd q
  have lower : 2<q.minFac := by
    have lo := prime.two_le
    by_contra! le
    have eq : q.minFac=2 := by omega
    exact odd (eq ▸ div)
  have order := seed_order prime lower (show 2^t∣2^t*m by exact dvd_mul_right _ _) (div.trans hit)
  have size := Nat.le_of_dvd (by omega : 0<q.minFac-1) order
  have floor : 2^(t+1)+1≤q.minFac := by omega
  have sq := Nat.minFac_sq_le_self (by omega : 0<q) np
  exact (not_lt_of_ge ((Nat.pow_le_pow_left floor 2).trans sq)) short

theorem no_small_child {j e q c : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (qp : q.Prime) (cp : c.Prime)
    (off : ¬q∣2*257*4196191) (coff : ¬c∣2*257*4196191)
    (small : c<607) (edge : c∣q+1) : ¬q∣257^e+1 := by
  intro source
  have cm := lift_child ok wr eq cp coff (lift_seed ok wr eq qp off source) edge
  exact (not_le_of_gt small) (ok c cm).1

theorem no_grandchild {j e q b c : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (qp : q.Prime) (bp : b.Prime) (cp : c.Prime)
    (off : ¬q∣2*257*4196191) (boff : ¬b∣2*257*4196191) (coff : ¬c∣2*257*4196191)
    (small : c<607) (one : b∣q+1) (two : c∣b+1) : ¬q∣257^e+1 := by
  intro source
  have bm := lift_child ok wr eq bp boff (lift_seed ok wr eq qp off source) one
  have cm := lift_child ok wr eq cp coff bm two
  exact (not_le_of_gt small) (ok c cm).1

/- A witness on an odd-coindex sublayer excludes every odd multiple of its index. -/
theorem block_layer {e t m q : ℕ}
    (hit : q∣257^(2^t*m)+1) (ban : ¬q∣257^e+1)
    (cop : (2^t).Coprime m) (dy : 2^t∣e) (oddpart : m∣e) : 2^(t+1)∣e := by
  have d := lift_index (cop.mul_dvd_of_dvd_of_dvd dy oddpart) hit ban
  exact (show 2^(t+1)∣2*(2^t*m) from ⟨m,by rw [pow_succ]; ring⟩).trans d

end OMA.Weight257High607

/- Bounded runs of modular squarings with explicit intermediate residues. -/
namespace OMA.Weight257High607

def checks (p : ℕ) : ℕ → List (ℕ×ℕ) → ℕ → Prop
  | v, [], out => v%p=out
  | v, (n,w)::rest, out => squares v p n=w ∧ checks p w rest out

instance checksDec (p v : ℕ) (xs : List (ℕ×ℕ)) (out : ℕ) : Decidable (checks p v xs out) := by
  induction xs generalizing v with
  | nil => unfold checks; infer_instance
  | cons b bs ih =>
    obtain ⟨n,w⟩ := b
    change Decidable (squares v p n=w ∧ checks p w bs out)
    letI := ih w
    infer_instance

theorem checks_sound {p out : ℕ} (xs : List (ℕ×ℕ)) {v : ℕ} (ok : checks p v xs out) :
    v^(2^(xs.map Prod.fst).sum)%p=out := by
  induction xs generalizing v with
  | nil => simpa [checks] using ok
  | cons b bs ih =>
    obtain ⟨n,w⟩ := b
    obtain ⟨step,tail⟩ := ok
    have h : v^(2^n)%p=w := (squares_eq v p n).trans step
    have last := ih tail
    simp only [List.map_cons,List.sum_cons]
    rw [pow_add,pow_mul,Nat.pow_mod,h]
    exact last

theorem from_checks {q b t m : ℕ} (xs : List (ℕ×ℕ)) (width : (xs.map Prod.fst).sum=t)
    (qp : 0<q) (tested : checks q (b^m) xs (q-1)) : q∣b^(2^t*m)+1 := by
  have power := checks_sound xs tested
  rw [width] at power
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.mul_comm (2^t) m,pow_mul,←Nat.mod_add_mod,power]
  have finish : q-1+1=q := by omega
  rw [finish,Nat.mod_self]

end OMA.Weight257High607

/- A short Lucas certificate for the modulus at odd coindex 79. -/

namespace OMA.Weight257High607
namespace Pratt

private theorem fold_sound (p g : ℕ) (bits : List Bool) (e v : ℕ)
    (hv : (v : ZMod p)=(g : ZMod p)^e) :
    ((bits.foldl (fun z b => z*z*(if b then g else 1)%p) v : ℕ) : ZMod p) =
      (g : ZMod p)^(bits.foldl (fun n b => 2*n+(if b then 1 else 0)) e) := by
  induction bits generalizing e v with
  | nil => exact hv
  | cons b bs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [ZMod.natCast_mod]
    cases b <;> simp [hv,Nat.mul_comm 2 e,pow_add,pow_mul,pow_two]

theorem checked_pow {p g e r : ℕ} (bits : List Bool)
    (he : bits.foldl (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : bits.foldl (fun z b => z*z*(if b then g else 1)%p) 1 = r) :
    (g : ZMod p)^e = r := by
  have h := fold_sound p g bits 0 1 (by simp)
  rw [he,hr] at h
  exact h.symm

theorem binary_pow {p g e r : ℕ} (width : ℕ)
    (he : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun z b => z*z*(if b then g else 1)%p) 1 = r) : (g : ZMod p)^e = r :=
  checked_pow _ he hr

theorem certify {p g : ℕ} (fs : List ℕ) (hf : fs.prod=p-1)
    (one : (g : ZMod p)^(p-1)=1)
    (steps : ∀ r∈fs, r.Prime ∧ (g : ZMod p)^((p-1)/r)≠1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) one
  intro q hq hdiv
  obtain ⟨r,hr,hd⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp (hf ▸ hdiv)
  have eq := (Nat.prime_dvd_prime_iff_eq hq (steps r hr).1).mp hd
  exact eq ▸ (steps r hr).2

end Pratt

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem prime79 : Nat.Prime 143185921 := by
  let fs : List ℕ := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 59, 79]
  refine Pratt.certify (p:=143185921) (g:=13) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=143185921) (g:=13) (r:=1) 28 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=59 ∨ q=79 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨by decide +kernel,?_⟩
      rw [Pratt.binary_pow (p:=143185921) (g:=13) (r:=143185920) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨by decide +kernel,?_⟩
      rw [Pratt.binary_pow (p:=143185921) (g:=13) (r:=90920979) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨by decide +kernel,?_⟩
      rw [Pratt.binary_pow (p:=143185921) (g:=13) (r:=134713552) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨by decide +kernel,?_⟩
      rw [Pratt.binary_pow (p:=143185921) (g:=13) (r:=102077060) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨by decide +kernel,?_⟩
      rw [Pratt.binary_pow (p:=143185921) (g:=13) (r:=105902939) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
end OMA.Weight257High607

/- Two companion exponents excluded through a second genuine prime-shift edge. -/
namespace OMA.Weight257High607
open Finset


set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem towers {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) :
    (2^28∣e → 2^29∣e) ∧ (2^42∣e → 2^43∣e) := by
  constructor
  · intro dy
    have hit : 66035122177∣257^(2^28*1)+1 := witness (by decide +kernel)
    have qp := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
    have bad := no_grandchild (q:=66035122177) (b:=613) (c:=307) ok wr eq qp
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    exact block_layer hit bad (by decide) dy (one_dvd _)
  · intro dy
    have hit : 79164837199873∣257^(2^42*1)+1 := witness (by decide +kernel)
    have qp := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
    have intermediate : 39582418599937∣5^(2^41*9)+1 := witness_for (by decide +kernel)
    have bp := prime_of_short_hit (by decide) (by decide) (by decide +kernel) intermediate
    have bad := no_grandchild (q:=79164837199873) (b:=39582418599937) (c:=163) ok wr eq qp bp
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact block_layer hit bad (by decide) dy (one_dvd _)

end OMA.Weight257High607

/- Checked obstructions for dyadic layers of the actual 607 companion. -/
namespace OMA.Weight257High607
open Finset


set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row0 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^10∣e) (mult : 59∣e) : 2^(10+1)∣e := by
  have hit : 120833∣257^(2^10*59)+1 := from_checks
    [(5,95869),(5,120832)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row1 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^10∣e) (mult : 71∣e) : 2^(10+1)∣e := by
  have hit : 2243645441∣257^(2^10*71)+1 := from_checks
    [(5,572610923),(5,2243645440)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row2 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^10∣e) (mult : 73∣e) : 2^(10+1)∣e := by
  have hit : 1345537∣257^(2^10*73)+1 := from_checks
    [(5,381934),(5,1345536)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 1345537 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=1345537) (c:=41) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row3 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^10∣e) (mult : 79∣e) : 2^(10+1)∣e := by
  have hit : 143185921∣257^(2^10*79)+1 := from_checks
    [(5,68257038),(5,143185920)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 143185921 := prime79
  have bad := no_small_child (q:=143185921) (c:=11) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row4 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^10∣e) (mult : 97∣e) : 2^(10+1)∣e := by
  have hit : 340695041∣257^(2^10*97)+1 := from_checks
    [(5,216099490),(5,340695040)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row5 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^11∣e) (mult : 1∣e) : 2^(11+1)∣e := by
  have hit : 114689∣257^(2^11*1)+1 := from_checks
    [(5,1671),(5,56022),(1,114688)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row6 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^12∣e) (mult : 1∣e) : 2^(12+1)∣e := by
  have hit : 319489∣257^(2^12*1)+1 := from_checks
    [(5,221394),(5,194275),(2,319488)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 319489 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=319489) (c:=5) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row7 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^13∣e) (mult : 1∣e) : 2^(13+1)∣e := by
  have hit : 124665857∣257^(2^13*1)+1 := from_checks
    [(5,58013600),(5,18137499),(3,124665856)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

def group0 : Finset (ℕ×ℕ) := {(10,59),(10,71),(10,73),(10,79),(10,97),(11,1),(12,1),(13,1)}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem group0_sound {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) : ∀tm∈group0,2^tm.1∣e → tm.2∣e → 2^(tm.1+1)∣e := by
  intro tm mem dy mult
  simp only [group0,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row0 ok wr eq dy mult
  · exact row1 ok wr eq dy mult
  · exact row2 ok wr eq dy mult
  · exact row3 ok wr eq dy mult
  · exact row4 ok wr eq dy mult
  · exact row5 ok wr eq dy mult
  · exact row6 ok wr eq dy mult
  · exact row7 ok wr eq dy mult
end OMA.Weight257High607

/- Checked obstructions for dyadic layers of the actual 607 companion. -/
namespace OMA.Weight257High607
open Finset


set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row8 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^14∣e) (mult : 1∣e) : 2^(14+1)∣e := by
  have hit : 163841∣257^(2^14*1)+1 := from_checks
    [(5,41446),(5,18553),(4,163840)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row9 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^15∣e) (mult : 1∣e) : 2^(15+1)∣e := by
  have hit : 11272193∣257^(2^15*1)+1 := from_checks
    [(5,3336105),(5,8426517),(5,11272192)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row10 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^16∣e) (mult : 1∣e) : 2^(16+1)∣e := by
  have hit : 786433∣257^(2^16*1)+1 := from_checks
    [(5,532536),(5,261979),(5,100025),(1,786432)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 786433 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=786433) (c:=11) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row11 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^17∣e) (mult : 1∣e) : 2^(17+1)∣e := by
  have hit : 409993217∣257^(2^17*1)+1 := from_checks
    [(5,19991573),(5,321240319),(5,287293655),(2,409993216)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row12 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^18∣e) (mult : 1∣e) : 2^(18+1)∣e := by
  have hit : 26214401∣257^(2^18*1)+1 := from_checks
    [(5,12380476),(5,11358580),(5,5226871),(3,26214400)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row13 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^19∣e) (mult : 13∣e) : 2^(19+1)∣e := by
  have hit : 13631489∣257^(2^19*13)+1 := from_checks
    [(5,11156064),(5,9843257),(5,4174693),(4,13631488)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row14 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^19∣e) (mult : 25∣e) : 2^(19+1)∣e := by
  have hit : 104857601∣257^(2^19*25)+1 := from_checks
    [(5,39529746),(5,68855921),(5,50693522),(4,104857600)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row15 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^20∣e) (mult : 1∣e) : 2^(20+1)∣e := by
  have hit : 715128833∣257^(2^20*1)+1 := from_checks
    [(5,349254321),(5,324780449),(5,272946923),(5,715128832)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

def group1 : Finset (ℕ×ℕ) := {(14,1),(15,1),(16,1),(17,1),(18,1),(19,13),(19,25),(20,1)}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem group1_sound {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) : ∀tm∈group1,2^tm.1∣e → tm.2∣e → 2^(tm.1+1)∣e := by
  intro tm mem dy mult
  simp only [group1,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row8 ok wr eq dy mult
  · exact row9 ok wr eq dy mult
  · exact row10 ok wr eq dy mult
  · exact row11 ok wr eq dy mult
  · exact row12 ok wr eq dy mult
  · exact row13 ok wr eq dy mult
  · exact row14 ok wr eq dy mult
  · exact row15 ok wr eq dy mult
end OMA.Weight257High607

/- Checked obstructions for dyadic layers of the actual 607 companion. -/
namespace OMA.Weight257High607
open Finset


set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row16 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^21∣e) (mult : 1∣e) : 2^(21+1)∣e := by
  have hit : 10410262529∣257^(2^21*1)+1 := from_checks
    [(5,2971389769),(5,875710882),(5,3099079742),(5,8804088703),(1,10410262528)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row17 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^22∣e) (mult : 5∣e) : 2^(22+1)∣e := by
  have hit : 167772161∣257^(2^22*5)+1 := from_checks
    [(5,61000272),(5,75270593),(5,84109193),(5,96278553),(2,167772160)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row18 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^22∣e) (mult : 11∣e) : 2^(22+1)∣e := by
  have hit : 645922817∣257^(2^22*11)+1 := from_checks
    [(5,62548215),(5,143956126),(5,61244481),(5,560629312),(2,645922816)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row19 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^23∣e) (mult : 3∣e) : 2^(23+1)∣e := by
  have hit : 2868903937∣257^(2^23*3)+1 := from_checks
    [(5,2240440993),(5,2303467662),(5,1820206925),(5,2455774174),(3,2868903936)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 2868903937 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=2868903937) (c:=29) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row20 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^23∣e) (mult : 7∣e) : 2^(23+1)∣e := by
  have hit : 19847446529∣257^(2^23*7)+1 := from_checks
    [(5,17376262201),(5,4763117718),(5,11907399848),(5,5591489389),(3,19847446528)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row21 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^23∣e) (mult : 25∣e) : 2^(23+1)∣e := by
  have hit : 4194304001∣257^(2^23*25)+1 := from_checks
    [(5,2842530382),(5,1771272553),(5,3798592526),(5,2393766371),(3,4194304000)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row22 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^23∣e) (mult : 31∣e) : 2^(23+1)∣e := by
  have hit : 378108116993∣257^(2^23*31)+1 := from_checks
    [(5,71115190911),(5,337098303036),(5,50156464831),(5,69188831349),(3,378108116992)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row23 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^24∣e) (mult : 1∣e) : 2^(24+1)∣e := by
  have hit : 2717908993∣257^(2^24*1)+1 := from_checks
    [(5,664562571),(5,1625421300),(5,125350795),(5,1830245508),(4,2717908992)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 2717908993 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=2717908993) (c:=281) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

def group2 : Finset (ℕ×ℕ) := {(21,1),(22,5),(22,11),(23,3),(23,7),(23,25),(23,31),(24,1)}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem group2_sound {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) : ∀tm∈group2,2^tm.1∣e → tm.2∣e → 2^(tm.1+1)∣e := by
  intro tm mem dy mult
  simp only [group2,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row16 ok wr eq dy mult
  · exact row17 ok wr eq dy mult
  · exact row18 ok wr eq dy mult
  · exact row19 ok wr eq dy mult
  · exact row20 ok wr eq dy mult
  · exact row21 ok wr eq dy mult
  · exact row22 ok wr eq dy mult
  · exact row23 ok wr eq dy mult
end OMA.Weight257High607

/- Checked obstructions for dyadic layers of the actual 607 companion. -/
namespace OMA.Weight257High607
open Finset


set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row24 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^25∣e) (mult : 3∣e) : 2^(25+1)∣e := by
  have hit : 88785027073∣257^(2^25*3)+1 := from_checks
    [(5,34145208856),(5,48142110841),(5,11449007132),(5,16787571661),(5,88785027072)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 88785027073 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=88785027073) (c:=101) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row25 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^25∣e) (mult : 7∣e) : 2^(25+1)∣e := by
  have hit : 469762049∣257^(2^25*7)+1 := from_checks
    [(5,353531259),(5,254581252),(5,32691514),(5,399060560),(5,469762048)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row26 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^25∣e) (mult : 13∣e) : 2^(25+1)∣e := by
  have hit : 1706444193793∣257^(2^25*13)+1 := from_checks
    [(5,554440557350),(5,1450020707814),(5,135876274543),(5,159753681511),(5,1706444193792)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 1706444193793 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=1706444193793) (c:=181) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row27 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^25∣e) (mult : 17∣e) : 2^(25+1)∣e := by
  have hit : 2281701377∣257^(2^25*17)+1 := from_checks
    [(5,1786813896),(5,1172990335),(5,1691045147),(5,1901233592),(5,2281701376)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row28 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^25∣e) (mult : 29∣e) : 2^(25+1)∣e := by
  have hit : 5838471169∣257^(2^25*29)+1 := from_checks
    [(5,515926632),(5,455119764),(5,3706534764),(5,762567720),(5,5838471168)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 5838471169 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=5838471169) (c:=5) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row29 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^26∣e) (mult : 13∣e) : 2^(26+1)∣e := by
  have hit : 3489660929∣257^(2^26*13)+1 := from_checks
    [(5,2002233546),(5,751531952),(5,441036319),(5,116631062),(5,1841841630),(1,3489660928)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row30 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^27∣e) (mult : 5∣e) : 2^(27+1)∣e := by
  have hit : 684510412801∣257^(2^27*5)+1 := from_checks
    [(5,302670545211),(5,201065769643),(5,639655608786),(5,81447154879),(5,667938176979),(2,684510412800)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 684510412801 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=684510412801) (c:=29) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row31 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^27∣e) (mult : 23∣e) : 2^(27+1)∣e := by
  have hit : 12348030977∣257^(2^27*23)+1 := from_checks
    [(5,10859362314),(5,4359552579),(5,11352751289),(5,757998686),(5,6590267761),(2,12348030976)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

def group3 : Finset (ℕ×ℕ) := {(25,3),(25,7),(25,13),(25,17),(25,29),(26,13),(27,5),(27,23)}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem group3_sound {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) : ∀tm∈group3,2^tm.1∣e → tm.2∣e → 2^(tm.1+1)∣e := by
  intro tm mem dy mult
  simp only [group3,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row24 ok wr eq dy mult
  · exact row25 ok wr eq dy mult
  · exact row26 ok wr eq dy mult
  · exact row27 ok wr eq dy mult
  · exact row28 ok wr eq dy mult
  · exact row29 ok wr eq dy mult
  · exact row30 ok wr eq dy mult
  · exact row31 ok wr eq dy mult
end OMA.Weight257High607

/- Checked obstructions for dyadic layers of the actual 607 companion. -/
namespace OMA.Weight257High607
open Finset


set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row32 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^29∣e) (mult : 3∣e) : 2^(29+1)∣e := by
  have hit : 3221225473∣257^(2^29*3)+1 := from_checks
    [(5,1949947601),(5,2470552954),(5,2144377846),(5,2910356532),(5,3095515366),(4,3221225472)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 3221225473 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=3221225473) (c:=79) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row33 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^29∣e) (mult : 29∣e) : 2^(29+1)∣e := by
  have hit : 1556925644801∣257^(2^29*29)+1 := from_checks
    [(5,643800956192),(5,1156153853887),(5,1480543470840),(5,1181221035572),(5,811789554941),(4,1556925644800)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row34 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^29∣e) (mult : 31∣e) : 2^(29+1)∣e := by
  have hit : 99857989633∣257^(2^29*31)+1 := from_checks
    [(5,380277195),(5,38496064753),(5,58730516931),(5,7705157400),(5,92520402418),(4,99857989632)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 99857989633 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=99857989633) (c:=13) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row35 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^30∣e) (mult : 3∣e) : 2^(30+1)∣e := by
  have hit : 7344394076161∣257^(2^30*3)+1 := from_checks
    [(5,5924197189948),(5,2989577758250),(5,6314131031941),(5,3243447042774),(5,5403249191190),(5,7344394076160)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 7344394076161 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=7344394076161) (c:=11) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row36 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^30∣e) (mult : 7∣e) : 2^(30+1)∣e := by
  have hit : 75161927681∣257^(2^30*7)+1 := from_checks
    [(5,34278073752),(5,11947367878),(5,58608031847),(5,4561235188),(5,32588335365),(5,75161927680)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row37 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^30∣e) (mult : 13∣e) : 2^(30+1)∣e := by
  have hit : 83751862273∣257^(2^30*13)+1 := from_checks
    [(5,68170754669),(5,48163089258),(5,47672491836),(5,62296898753),(5,40335343128),(5,83751862272)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 83751862273 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=83751862273) (c:=71) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row38 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^31∣e) (mult : 7∣e) : 2^(31+1)∣e := by
  have hit : 56311316217857∣257^(2^31*7)+1 := from_checks
    [(5,30527614688386),(5,47603061932974),(5,44240512320118),(5,48019641559111),(5,8102386636888),(5,55736929182077),(1,56311316217856)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row39 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^31∣e) (mult : 13∣e) : 2^(31+1)∣e := by
  have hit : 15968688406529∣257^(2^31*13)+1 := from_checks
    [(5,14940639119894),(5,15223491798665),(5,1408493088294),(5,9525761911821),(5,7473241782519),(5,13377008245088),(1,15968688406528)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

def group4 : Finset (ℕ×ℕ) := {(29,3),(29,29),(29,31),(30,3),(30,7),(30,13),(31,7),(31,13)}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem group4_sound {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) : ∀tm∈group4,2^tm.1∣e → tm.2∣e → 2^(tm.1+1)∣e := by
  intro tm mem dy mult
  simp only [group4,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row32 ok wr eq dy mult
  · exact row33 ok wr eq dy mult
  · exact row34 ok wr eq dy mult
  · exact row35 ok wr eq dy mult
  · exact row36 ok wr eq dy mult
  · exact row37 ok wr eq dy mult
  · exact row38 ok wr eq dy mult
  · exact row39 ok wr eq dy mult
end OMA.Weight257High607

/- Checked obstructions for dyadic layers of the actual 607 companion. -/
namespace OMA.Weight257High607
open Finset


set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row40 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^31∣e) (mult : 23∣e) : 2^(31+1)∣e := by
  have hit : 8594229559297∣257^(2^31*23)+1 := from_checks
    [(5,6508069761070),(5,4847653578641),(5,5024295021427),(5,4544159527862),(5,4285637147087),(5,5627360972063),(1,8594229559296)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 8594229559297 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=8594229559297) (c:=19) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row41 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^32∣e) (mult : 5∣e) : 2^(32+1)∣e := by
  have hit : 1460288880641∣257^(2^32*5)+1 := from_checks
    [(5,435357946141),(5,1285882407525),(5,1148293469629),(5,1197172080444),(5,1397188870646),(5,889242545448),(2,1460288880640)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row42 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^32∣e) (mult : 9∣e) : 2^(32+1)∣e := by
  have hit : 77309411329∣257^(2^32*9)+1 := from_checks
    [(5,74157015517),(5,76850798941),(5,71845807039),(5,22962691514),(5,52603409190),(5,47258802911),(2,77309411328)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 77309411329 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=77309411329) (c:=5) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row43 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^32∣e) (mult : 11∣e) : 2^(32+1)∣e := by
  have hit : 276381145497601∣257^(2^32*11)+1 := from_checks
    [(5,116637996580725),(5,74235874323381),(5,183255032078857),(5,185043897940841),(5,253185427785183),(5,83790799644235),(2,276381145497600)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 276381145497601 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=276381145497601) (c:=23) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row44 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^32∣e) (mult : 31∣e) : 2^(32+1)∣e := by
  have hit : 99591701659649∣257^(2^32*31)+1 := from_checks
    [(5,9067557933148),(5,8122410755401),(5,39264503863764),(5,58912926080670),(5,67161369461790),(5,75090461004530),(2,99591701659648)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row45 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^33∣e) (mult : 9∣e) : 2^(33+1)∣e := by
  have hit : 2783138807809∣257^(2^33*9)+1 := from_checks
    [(5,1955450323009),(5,1474857549149),(5,666905401071),(5,2719549899305),(5,1579745750845),(5,2642443213252),(3,2783138807808)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 2783138807809 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=2783138807809) (c:=5) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row46 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^33∣e) (mult : 11∣e) : 2^(33+1)∣e := by
  have hit : 81638738362369∣257^(2^33*11)+1 := from_checks
    [(5,36590247500503),(5,80877073453054),(5,13900083892824),(5,33220052694998),(5,19671007715038),(5,14710378001843),(3,81638738362368)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 81638738362369 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=81638738362369) (c:=5) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row47 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^33∣e) (mult : 25∣e) : 2^(33+1)∣e := by
  have hit : 12025908428801∣257^(2^33*25)+1 := from_checks
    [(5,10447146646896),(5,2752729561672),(5,8541668697563),(5,8341419028365),(5,8436115519657),(5,1751142565324),(3,12025908428800)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

def group5 : Finset (ℕ×ℕ) := {(31,23),(32,5),(32,9),(32,11),(32,31),(33,9),(33,11),(33,25)}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem group5_sound {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) : ∀tm∈group5,2^tm.1∣e → tm.2∣e → 2^(tm.1+1)∣e := by
  intro tm mem dy mult
  simp only [group5,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row40 ok wr eq dy mult
  · exact row41 ok wr eq dy mult
  · exact row42 ok wr eq dy mult
  · exact row43 ok wr eq dy mult
  · exact row44 ok wr eq dy mult
  · exact row45 ok wr eq dy mult
  · exact row46 ok wr eq dy mult
  · exact row47 ok wr eq dy mult
end OMA.Weight257High607

/- Checked obstructions for dyadic layers of the actual 607 companion. -/
namespace OMA.Weight257High607
open Finset


set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row48 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^34∣e) (mult : 3∣e) : 2^(34+1)∣e := by
  have hit : 206158430209∣257^(2^34*3)+1 := from_checks
    [(5,189971263522),(5,107815966041),(5,8270940348),(5,184180894555),(5,64591211599),(5,171880845977),(4,206158430208)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 206158430209 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=206158430209) (c:=5) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row49 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^35∣e) (mult : 11∣e) : 2^(35+1)∣e := by
  have hit : 298586126417921∣257^(2^35*11)+1 := from_checks
    [(5,177673059316601),(5,191742846869262),(5,178507781533069),(5,268016742743504),(5,208489482225187),(5,4983681743030),(5,298586126417920)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row50 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^36∣e) (mult : 1∣e) : 2^(36+1)∣e := by
  have hit : 762236435955713∣257^(2^36*1)+1 := from_checks
    [(5,546795285957884),(5,578797971627341),(5,219710646994354),(5,262743422907935),(5,508325607850945),(5,148696952887750),(5,650816191063194),(1,762236435955712)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row51 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^43∣e) (mult : 1∣e) : 2^(43+1)∣e := by
  have hit : 474989023199233∣257^(2^43*1)+1 := from_checks
    [(5,293421946892116),(5,463532308023049),(5,185628488815032),(5,285684444136963),(5,18639506155688),(5,140659198196930),(5,359539929499911),(5,262332770507967),(3,474989023199232)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 474989023199233 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=474989023199233) (c:=101) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row52 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^45∣e) (mult : 1∣e) : 2^(45+1)∣e := by
  have hit : 342625415401046017∣257^(2^45*1)+1 := from_checks
    [(5,17979984001490506),(5,143315754288009500),(5,325173696277142378),(5,78200554364268855),(5,193486752653161672),(5,54843777959166868),(5,75164731343589849),(5,205552759515655059),(5,342625415401046016)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 342625415401046017 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=342625415401046017) (c:=61) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row53 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^48∣e) (mult : 1∣e) : 2^(48+1)∣e := by
  have hit : 31525197391593473∣257^(2^48*1)+1 := from_checks
    [(5,14873439359356110),(5,16932371484312470),(5,22177335584309435),(5,1186607306172775),(5,21840562967039834),(5,14269775973136270),(5,9983396855507196),(5,9828865678462816),(5,14451738117564074),(3,31525197391593472)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row54 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^52∣e) (mult : 1∣e) : 2^(52+1)∣e := by
  have hit : 164552523184863182849∣257^(2^52*1)+1 := from_checks
    [(5,154122429402488500287),(5,14507759753534557369),(5,67074762497910988380),(5,13855961911223037011),(5,130048574623291902836),(5,51834364478772269916),(5,95908947493429346793),(5,73331073043775899694),(5,122519716788036204480),(5,23234952126015652501),(2,164552523184863182848)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row55 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^91∣e) (mult : 1∣e) : 2^(91+1)∣e := by
  have hit : 133697524242821069689105416193∣257^(2^91*1)+1 := from_checks
    [(5,87415297090366459010102095860),(5,107429991139741751828447951420),(5,55219340789266010264364381214),(5,19872787735972634110108237050),(5,9702561537825242531048266790),(5,101344487870972599666154131698),(5,74413393921894814027728342976),(5,44517832443003227367031868579),(5,131635333769397321172874557431),(5,58268162210859872789573109931),(5,101240637139802097495270712075),(5,46025964724631606792050804452),(5,66921359716612920304092483178),(5,75774342166972172794602112471),(5,84909134515798802019691558024),(5,108436949837168126465322086635),(5,53007186903489928622135604407),(5,51134636158019037608898882813),(1,133697524242821069689105416192)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 133697524242821069689105416193 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=133697524242821069689105416193) (c:=11) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

def group6 : Finset (ℕ×ℕ) := {(34,3),(35,11),(36,1),(43,1),(45,1),(48,1),(52,1),(91,1)}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem group6_sound {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) : ∀tm∈group6,2^tm.1∣e → tm.2∣e → 2^(tm.1+1)∣e := by
  intro tm mem dy mult
  simp only [group6,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row48 ok wr eq dy mult
  · exact row49 ok wr eq dy mult
  · exact row50 ok wr eq dy mult
  · exact row51 ok wr eq dy mult
  · exact row52 ok wr eq dy mult
  · exact row53 ok wr eq dy mult
  · exact row54 ok wr eq dy mult
  · exact row55 ok wr eq dy mult
end OMA.Weight257High607

/- Checked obstructions for dyadic layers of the actual 607 companion. -/
namespace OMA.Weight257High607
open Finset



set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row56 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^93∣e) (mult : 1∣e) : 2^(93+1)∣e := by
  have hit : 4892339035255822846401338933249∣257^(2^93*1)+1 := from_checks
    [(5,2517327740841159243039960271268),(5,4310252374734839106119876441774),(5,3210666250376648082056849149683),(5,4247681113851994862804205481649),(5,4576248729749693461161494654472),(5,1355429630443634361140676510597),(5,3942512388502746348610154585317),(5,3765241641512852225735403185022),(5,2031144864434116729638926884397),(5,1615460619953187307914205768060),(5,4150807962450920078530691774939),(5,1150329487673085564669359867619),(5,4553139595528411697737880238189),(5,151486862789172123016366591405),(5,3241959429741257576178314430074),(5,3855768320435521059282900022753),(5,4791084888980593752137218178783),(5,1377399662950858341308406254647),(3,4892339035255822846401338933248)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row57 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^110∣e) (mult : 1∣e) : 2^(110+1)∣e := by
  have hit : 3956530206203538652940238202865713153∣257^(2^110*1)+1 := from_checks
    [(5,3473306445764988178370210545349131173),(5,1401299841171672326033166863184784409),(5,2785257927651078601863322284352259435),(5,3833966283716191932486608984451294899),(5,3335356025401854491171188746195164155),(5,82737840200459238542986568504181554),(5,2566834024112780527609549500032570198),(5,2696841136755683922299582739084224386),(5,2470559913485017239078816399691686906),(5,485490302417733016417500622286759639),(5,3621663197284039369675922002776618912),(5,617381136088590911863427884712915798),(5,416828953111063657760696597438331108),(5,3233429172166607587705566603670877935),(5,2390433032009589574116277950781382356),(5,2475521289484196126483373077767860118),(5,2923871394667844556411559972384558818),(5,3478053481539016439637310383705023052),(5,3004881641119990092745161685993806169),(5,1547695211455279876367233390987432033),(5,1862869436087451212224971733634116039),(5,3956530206203538652940238202865713152)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 3956530206203538652940238202865713153 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=3956530206203538652940238202865713153) (c:=7) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row58 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^118∣e) (mult : 1∣e) : 2^(118+1)∣e := by
  have hit : 1917411383919741146663741684454397050881∣257^(2^118*1)+1 := from_checks
    [(5,712243502734317128355827047128110634561),(5,381053428233732024793904328403933534491),(5,589105514038952915886805351414783277636),(5,1111281316516924447290469369806333456495),(5,713728537874487513017131305148846286891),(5,327307759348463543162917083200549628693),(5,602511135805398932432308511310874295534),(5,218419886166834500987580976590081127537),(5,1428539848520119541293259233956838271159),(5,1456854569237021552768317849544586104745),(5,1848442493606927594270367452345868101955),(5,127970332924624647284156628625620147288),(5,535129609869929325879071730248908778440),(5,1753991686302066018731002673725040212205),(5,1650930024626193769434556970322128865086),(5,898888292371469840640642548316643827906),(5,1718782739502379056008795385283859806498),(5,528179876964530043042665523093605159378),(5,1451463167587285509151114110281073192388),(5,1601948445316911953820916327120983223652),(5,1798060861676167024282100194168493699229),(5,55997401649003859260226492861719019911),(5,190966686951027569435391892587961549051),(3,1917411383919741146663741684454397050880)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row59 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^161∣e) (mult : 1∣e) : 2^(161+1)∣e := by
  have hit : 52614058943912505055332653977786188707613571547137∣257^(2^161*1)+1 := from_checks
    [(5,5146743572553586051120447406727910911035577132801),(5,25942581678259817282970471300312754924777096511657),(5,30416936916425027861699050872335820945080360242766),(5,43476599545403842946464173075024725211473890944750),(5,30269291738491089074639448339495960347004373021463),(5,27957922392650485057870854616971357847950956122037),(5,24339351500712053744274553258770053255164126951301),(5,24610780591174040305597761482075644027806925981803),(5,3042865727346839535438949502107306994995222389094),(5,5206799522468954080121985807428552328004407562005),(5,35558069268353223631357909315267635053787847631445),(5,34557643992937857728713285929688730658059649489684),(5,48381462711086874805307306124634399412409562594111),(5,32917960028197021006736951189351896314182064559618),(5,22855129112304752703729128566441092639024085460005),(5,26411102536474686939678074574121060974708871281164),(5,51389634086277418940945418794975496319996924777402),(5,25444196428163376230903026132024042489065368556236),(5,36284922373554409626549498469214892444898976639520),(5,51640238646332025613634915551125164819743570327280),(5,26135916972251886908419971015547756180614003369194),(5,5325632808683855163899831789592965811017647574140),(5,49030896023509237393560008216409671059816269457778),(5,26113079233999769217405294908340363437549758753481),(5,16459099961678721286142789130326176484407327719552),(5,32949210609264519181168080262027418480387360298197),(5,7597726752780726431684199639254783458769934695674),(5,48521009495850683090016264207909956454241805298946),(5,35060758123026761446936633991640041176471324861028),(5,13213375332038565466102855751544661755638184725043),(5,3184696417607255190155464963168245226078867181519),(5,7253554917687775048237056),(1,52614058943912505055332653977786188707613571547136)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 52614058943912505055332653977786188707613571547137 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=52614058943912505055332653977786188707613571547137) (c:=59) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row60 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^194∣e) (mult : 1∣e) : 2^(194+1)∣e := by
  have hit : 17324800789667238908186778808053159308442501026720735255592961∣257^(2^194*1)+1 := from_checks
    [(5,2170289153441293687157107477614664281393955315142827293989677),(5,8977535816241848236603491248962472406316152977848199573334758),(5,2740839742060740854756338930811133359638797695409891010289293),(5,16600624699827604966728609339279853463093418725011610630582170),(5,15815385753568473962809092001338773066250758468371437188198594),(5,11405973435012728303472499620908779070075770610310728094880894),(5,14787284390468403870176659221923898389580615064617726751144472),(5,7218154602967669184782264103752362121210705019344436993595552),(5,3321563856958344299413750508683364135330761688785814647706237),(5,7176488138347515449096760620106705395031755667368826364615099),(5,10193252247072321080314666927078965566433417962139954925188683),(5,7804159187329113667068284029728371637797166665522585962561354),(5,424524307695532592158956654830356503080271379738533938411608),(5,7250860380391302560238454574310968752978018478120487786867049),(5,16822347233785859450356919890471452940029538657808187104107098),(5,11342247910553525719129215126277194281078880708070501206840792),(5,7405506966296600795121062962650508315368877467645622454268601),(5,642840799125794043060695215653890877544098100799748886678752),(5,2232268779948965005247136090877965458901573768548715426520487),(5,16345193196804081858155245422167948421760983349540960826199316),(5,17061118813580495300141597078901022462235648945181881482086727),(5,8144912102416203307214808355403746389049544988327786108351946),(5,6335789964984377693054512242555646210780981529916761081628490),(5,1098012510602592528194158781664597044318920791584250469521219),(5,15513381732696188913965512507965365055046564132190482221567151),(5,12037252313098155946514790345489778903257186412235765304937495),(5,8006086119426681956402822720059189712769729291188932729066420),(5,13112230886229293625068186056683535139121669406992686575097352),(5,7536030177076956603084850421386362901419071016532323915794950),(5,7118610002561067734300463398859048729846949973838705076166374),(5,11896911916715450565000501966937740598222817030108498715132007),(5,5375679351579106211980086410607512026272606455192188982522615),(5,10895846123073629886880482996252405755801627264560497412390285),(5,10951415172154592012013896834144450898297104414573383289251452),(5,15964867089178874912930273073972452731440991869640062989380944),(5,1242049588886893708328454671028505644751908820142261132842785),(5,11277166911274855343529513649551723027389139667907572048642566),(5,6737921005909703270248768907105846042692814483818784063497718),(4,17324800789667238908186778808053159308442501026720735255592960)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 17324800789667238908186778808053159308442501026720735255592961 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=17324800789667238908186778808053159308442501026720735255592961) (c:=19) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row61 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^205∣e) (mult : 1∣e) : 2^(205+1)∣e := by
  have hit : 8124678751773454833140160338876918118352258336565800575283757057∣257^(2^205*1)+1 := from_checks
    [(5,7840211467282198736427519958133177903408754332872493255335949485),(5,6208048006377444258156193202812204541129967931837974459861049050),(5,2730192586196867241330847653665351735816446653827534836940282898),(5,5196952526360418776038063585989414503643003939048687241308359119),(5,3891018523142314089552353530167513177314608906942723817335052314),(5,1730300276602517895499596467886373417871226126562022400215900750),(5,5324319444234724824506849988499053646550777868273554772052128964),(5,3943489293558980438406273628358134346819238967691646186454073935),(5,5403910205779665430913393029826256354885676991090485296295285948),(5,5125335818817398975298246377680919245499989776059771341523688966),(5,2782556877445034573264156047641780521784968002045791591482881734),(5,3546653170603121919862577987786392001020717704261267419412666524),(5,7462439813987156469550972785370453577104307006289789750202553238),(5,2807831407016595300154530089561255640297879653206936004813109845),(5,4793572619434681314072671942033726047932574119623941732026289768),(5,3803741508583623853028324075085745982829942253288001109057423655),(5,4484901191162944282393487196609223388521153452450927145144627540),(5,5348847109635728941255648745771586104972462453766037482512419608),(5,630238370533899416800581025246370737006173798385408894023209322),(5,2755020258988893341210806435001779411292882135907808205189614486),(5,6878477811921001794526224840065934378684047253014417935414337909),(5,8040570956946817916677443399236542862170557842490791465158435011),(5,6511614122502368403743192270949407879726184973489432370854030330),(5,6735617633623938943430377286992944078322758391253556002532549360),(5,1035792146004197538008521434903985260676176084021912235953796070),(5,6630562564274114879951812183843457954136211672227240774902192802),(5,392527943047408160528340751416205908449802402274579488086288742),(5,7375393468657511214300570493451650038062145747452668202668331652),(5,4047233715526441069461597151669016756121022341823451821737509194),(5,4994594578555533187738146396287010984346931215673487032433960136),(5,5442144708451847524047552920990864650488544863193840672005142822),(5,7395613761238729812549522322687662398912917186937021185709631043),(5,847353885170941049833956094315861146369534446653940613667572507),(5,7531660075356747302245028032051504248485847749984214317294365934),(5,1057106361494954303805140720475900898371616188592356014589398974),(5,5814247280330604310637546822164483232468537388538755926455908009),(5,7389572889638502415352483364320055122857584859800456547176616577),(5,4334322132552708323466176239510265096975776779591655376565141096),(5,6470240082180460948385280183246209581863147182759891477140942967),(5,2458396870445379185383308991602794333319679464372966190805839958),(5,8124678751773454833140160338876918118352258336565800575283757056)]
    (by decide +kernel) (by decide) (by decide +kernel)
  exact block_layer hit (no_bad_divisor ok wr eq (by decide +kernel) (by decide)) (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row62 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^250∣e) (mult : 1∣e) : 2^(250+1)∣e := by
  have hit : 141121608757979113172477137979338387696172793811249437423088930509644126748673∣257^(2^250*1)+1 := from_checks
    [(5,131177680263302284391066300803453359759062536674893711844319054121088616243201),(5,59840864848630248715030488436533179627464598146464361595437829202223755577785),(5,19892637437740012504291064089474414248494645800463071124852555384001184154946),(5,106340776720732914874059498429934727604455980785706018776105660856921970865035),(5,133138814047258873786496890029843426681755256552106959478212295285777532789736),(5,125071024768405869357165147210363798507666337445103498028718365371083913864203),(5,99958084883425645111976988026951628694018724431482962983777983523624462531524),(5,54510698761927699951501502375111282479740345169717482371002599168623382875771),(5,96784701178932952604949738262344256242147373305673064518703624971972586515824),(5,125180059719590556147518854777121972852617600846167655669574257777075974999286),(5,46399688966736761769466363485413820104191470815292812929962338249363866981598),(5,53694704541753864079234900952693330756151293060974476454805106773492883749657),(5,60771737050230128426544506254463192148904146642484726566714285220274509279377),(5,45933995695998113070446343034585796202454138917039860544021950664708493256492),(5,122660103028266395478469072890841602604921107090017454133477983861160096584638),(5,73524892936512878364079923545121387329496284087055095573361769458811937068510),(5,28343934259166567075666481313563786809765120216427985317988060447480381910103),(5,10163992611126463875502330352488766893832809055443440298800200244043912035093),(5,65396281693107770899474010836844756388407993248167664503538351440644713194618),(5,23933483914186757513729530504931302583876576691698500477562209899512093525799),(5,130776405646902477423179492356544770626878066279180232884824469352730130071163),(5,26168246219427605110253729234480908577173208439092904546690655677183014598085),(5,106360692217227565362054216238883410793504436882780888664197710405154145086054),(5,136862184623523612636274547505632823726412638441370772108208178094770781997149),(5,33467409383529141601807681778957547186489254546917623661073670960288290134350),(5,30648458812366778632758200969737263355695994105846402055795154635373516330661),(5,25576830638880021526225252992704339406679182111622564756186811395744751017102),(5,27607168066596559777452048251350509104112691037605415219775487604318053055368),(5,75216399630406728419752289024339736197823300106700062438075652827277804544677),(5,70384631211686034060324525028124041260471527200521192387527302368676911433228),(5,31524643226256568862860499854143143843550350260816313087306265199675995251583),(5,65235824947998063006084513679392064315882229203719596271119706148645795901035),(5,9799353903114478695038760449330846744251831367456833410049328499483256982182),(5,23434731101169577781246501315613986303801693231224753378808031347662696754065),(5,61239221210770978010474812486569791387750175903512019051024380866242181546058),(5,133761595752083353420975039942920483548835824872475622830798786106689815461599),(5,42460895228289399039515852923416395161967936231936030744390065997370330715958),(5,51228560668672148780528560222436106861205958799461107126834519566102374633136),(5,90565356824495643111194746584416499782715864043395314679391831000548610993506),(5,32597966496762248214296855237949298789246957531349423170847216977659722036064),(5,51938502629908444364944535909970987602089240984327271436865860310398283535349),(5,90607603123480723228622291143721306576804176414504524524163044668309321307594),(5,80997708746496522302785080673872421405441066244886613444752578435009815541793),(5,69082368362996865804217133136026592643539544255966172360936325148655070518661),(5,84302445066046021949282685720291507941166128327790234069725594782269237523431),(5,61759812351092221655675667071762998361416562805214613575351260387577486248593),(5,88735510357416053013211415561292737782564474635247547634303674814022017472507),(5,44561306848228740872347085436902335607225436614567923678753090226912185242235),(5,48034781123822729942503366868850229924346943709686199569321989312808338093210),(5,141121608757979113172477137979338387696172793811249437423088930509644126748672)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 141121608757979113172477137979338387696172793811249437423088930509644126748673 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=141121608757979113172477137979338387696172793811249437423088930509644126748673) (c:=43) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (by decide) dy mult

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row63 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^271∣e) (mult : 1∣e) : 2^(271+1)∣e := by
  have hit : 3961223288054025683671715294382331520575532695254753242552523741733234519051245453313∣257^(2^271*1)+1 := from_checks
    [(5,131177680263302284391066300803453359759062536674893711844319054121088616243201),(5,3712164278865084957646946273090389883019843005134504224598076525773664556500305416984),(5,666322441370682742301627574239515516198547489275053755578731491238511478309711941913),(5,801025596504255336328763419414237509643814083766372969848966689213660137066771494980),(5,2137249559136261418838861380172209402098056202737952487179375850133741752768202603420),(5,1287351748785751861116073427320432817428339484660217091672594021225086568347180149719),(5,1925620517271280884624842432540368579911198826487948640180719322864276575809830278884),(5,1222330418869151145439649583212299904267758538552666781136716590963048850778272515354),(5,814796875880019184049093209659481478511968640523402935046021605107065938380529667300),(5,11264323660507845718703629582415002570978968617476887607196605185375140503422321769),(5,2840424062294766864115313241745101726865091969957413852582055925178275171481610961452),(5,1795669814348266811306512527988724419742048796273387454681297727528296742106367042457),(5,3649856318314673220083284843033522935117005333841941794192197546357598243075737141448),(5,2283799139704710921344954889353125936123534170645984420685077308836495722930551364340),(5,1174975433549766080622826388877064149441442532261926201941198093796729385673380251421),(5,535161501008223970885566098743725449488296340419466510628284253484294975231384678512),(5,493839033375323557262390915717151345511498845347656923027182472083566715815869043385),(5,970401675904028368431237666424454600368361172553519866262741094082054400900537708590),(5,3923507788384777096659846572387839442996980333097716551426252209692455218286874310992),(5,597548939818029336349431526275961294594930596442531795391543507977027372707266183244),(5,1199629471431552173156706103267044666171861070202590208431457645624180607288440899231),(5,3489036610442239782462038474069607503604809110131366040426561472362193500021845180514),(5,1278225141053479486696225973993951543352926404072136341352272740825458053355391605125),(5,2679779977512609632326883365692037329670260147821015143341192141656409428230174720974),(5,2766824683547831066120500098270345227913299690711836973224502442774307040059267473764),(5,2482925697733886666606159163218154524814627166723078810985985210450912752828388062230),(5,2617324553744224150535313391827296502754156432939527962515129426411429135117422968728),(5,1751200824752723886634765491605570492487004792038532478424628470370791820435389927966),(5,540919102382943667217041191460578011212741041175682620962775298377631583278741710786),(5,3744657367025322261592176224134162866437281996337849538513655998393624668648252329372),(5,273462417660070982794322472983522520991800963750653394836111903497461495148191880130),(5,3081979436175430943250492276236073556390930430798124796855513566028054642754715351086),(5,2916016461755336613112442425145268270024520117952111069107007208977908411354309282071),(5,2488181394236638419293529996046382559451263772802264342514490210517523443152128891436),(5,1487437883426052927302054544053753620443613548849863650130736281033151566380532802282),(5,2501198387604628021246755854771759294623889290024868006720921050862473507664443173600),(5,2275349828466995298735899445320511144383116941410579576576936007898090295048977558138),(5,1921604001304505862784022449549290429185612019993824300357028794173467628301592729519),(5,173971066329422858764609756886337517526226533519315684656719503496754031963815112800),(5,1918440224166449758489237962782418169837881095778553679306867428432017686703200806913),(5,1059944778516202720480133973537360644383840913343418849477064881877574355427617699759),(5,2110080836186970258946938345217371201179683261979080246496513685995263121749501853476),(5,3598755843043594086976278398659066121967347815624066827871963038339778794249000146759),(5,1638290502514908148009173559794863794882384514121387912829707457850016875796808747946),(5,660056535447958718677835329621620875943619046477421376270341121224330351333522727160),(5,258746133057786738331148597117644247959077637229351137618547398131375213408046102100),(5,618620342770987195823879072062737209817874466979488513463139646136437536497738793776),(5,3921291475172812735663590292788168548394557412233830177704464836331184198315427689989),(5,3310852763004460176982301884489513671853972028550062771052176241758257912512849759753),(5,2173998715964841416187464744475806842214604035908163725432223987759817876236303065780),(5,2092294559651117298638656862385331200113662886279685578672944782823093648994387325812),(5,3364853472918291342522984485685107520826993985587984734249719760016009036309600923515),(5,1485575026166092760366819677087953460190194584198560276633033743037068003703250822241),(5,3839760656921626854569635668234176608673661481465121062970586347367970779680853464163),(1,3961223288054025683671715294382331520575532695254753242552523741733234519051245453312)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 3961223288054025683671715294382331520575532695254753242552523741733234519051245453313 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=3961223288054025683671715294382331520575532695254753242552523741733234519051245453313) (c:=11) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (Nat.coprime_one_right _) dy mult

def group7 : Finset (ℕ×ℕ) := {(93,1),(110,1),(118,1),(161,1),(194,1),(205,1),(250,1),(271,1)}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem group7_sound {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) : ∀tm∈group7,2^tm.1∣e → tm.2∣e → 2^(tm.1+1)∣e := by
  intro tm mem dy mult
  simp only [group7,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row56 ok wr eq dy mult
  · exact row57 ok wr eq dy mult
  · exact row58 ok wr eq dy mult
  · exact row59 ok wr eq dy mult
  · exact row60 ok wr eq dy mult
  · exact row61 ok wr eq dy mult
  · exact row62 ok wr eq dy mult
  · simp only at dy mult ⊢
    exact @row63 j e V w ok wr eq dy mult
end OMA.Weight257High607

/- Checked obstructions for dyadic layers of the actual 607 companion. -/
namespace OMA.Weight257High607
open Finset



set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem row64 {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) (dy : 2^273∣e) (mult : 1∣e) : 2^(273+1)∣e := by
  have hit : 364250417292324200797399107529409794995451282322276160234714826826044553475976593409∣257^(2^273*1)+1 := from_checks
    [(5,131177680263302284391066300803453359759062536674893711844319054121088616243201),(5,150813081760832113094224703191171972183420286949054164684091865088586398540013899308),(5,68496488029663311491834212302648992217753911043289142405452898728426378574359048891),(5,56017469425358440004806489587035608546096149083731515079727121104951607586775219812),(5,281447245275877684712626091255533829693627748130300238304484192707986832163023195820),(5,185883867751661486825127639311380769939791669321729799001324674686290312968464195621),(5,26184247330113558871015096201056716014310595234171107318367798923062537345546181657),(5,51914975104050007489758262852226779692790707851365041247277214366835466836361948462),(5,334764460491728057575302560127227885520715527916276861794806781497096791903735683763),(5,302880155523801574361170180026327986278272688079421882724782719911754386794173318588),(5,308974100309503344676984614797141268975724903025925878186400419848429506906564554355),(5,17603275251558052104115055963669559540141046150486794799931810185705904044053639157),(5,288307047850801512659652932380705498881207356002531961537478889937338152397991385228),(5,292614478570242681279932579031932391865598358706203804133273981611593537150867358498),(5,242720161269318118110680322581819747071598763357971820019704108381779925506623549198),(5,196761357390878379650853156384468780404477090225181317359336187017984663434622865374),(5,270217336972977733493388561267355847687197497021095856488504948360278922854750294247),(5,80724545933906229714567603738657765172672969242102753069425040063552211167116624208),(5,66521765741873494668611079412152624774925754932066852367654633281474401514711626503),(5,315203185439896675197888055500684176226523358633000050857868208614313384323907458715),(5,329264227947501320014038386398049182262384103937252455460101100360176923886186199411),(5,138173499238644796026951108118310668463553797652601695612113475916135029596207104569),(5,29851310905046134659636899473113236083800732756615419041348127866510483823206126928),(5,157040056816617819542303206113707652153750886485362703116020325496567241915327819038),(5,129106526483611677459624347863025492743251842968251723490711941018254942112938415999),(5,8933509998839389479713312906078806496759128816297514613749899655255253113360138003),(5,69050855983470197703361624830971521062063390518454938649482914549131331589944644916),(5,138399387157501276608396719457685360135040367025494305377427816505390972794025021795),(5,270938109425847948020660232838852661976599340820834943066223947836189353377079183380),(5,90378759486967009423250670602309090690487982560594667509358386305485466649879494398),(5,64433837342436493311864479992806913833624425088925203536498230843859578228892029315),(5,50703942073379831620189621876634238515333401625637637771587420613747656140510350338),(5,142216919525449027788078913503519741052663537934936052870888355538357153009304979602),(5,355281815822980884499196373174200020775950707349541793711614734771810993779133568284),(5,121604137150191960118015891917472141726229071293889346453780295731964021379696943603),(5,131668922591710976578633126193685874084511444100409682648282996962042905038907286248),(5,118493760415883504043785295136683838562399757502005307027977648791777349210232265025),(5,59010906881144120148250251068662946904745829906418828437877543680179595455161877659),(5,65347692097452594847688354452657269626874029105064330597802641368219672637079279802),(5,342973332371292260307289037559883146543420103417218533091850941495735562922883272051),(5,270076703590483537687099836844747006299556800621582373601700163546841923392011646065),(5,350779976704787691987214281412447057636831893331169561830913306066097813380004055910),(5,274817027124894418125345437371538058678077299707873477538146373833288446653650328390),(5,47503807485691856616012547261465289834998367861573434485661958875235148827261554652),(5,318652079998809548140098128013965309581739366567929316250827678115431724377975407568),(5,273372604242131482777291786240787497513208479572949074532795800627192643641031464713),(5,329970429601805152843635701596079833578653768154721042486288358364540102173464681563),(5,71735290754055334685161863221098243319791079004820680610541135343096451722628218403),(5,190070292178254884963497544858713134243511679217377743756291905992973132147981187122),(5,235294504421491950092623168058698534881592987236552551523413023323243532265893265772),(5,200801592236046179258289333643215557517886509572150255807077003668479344968783865548),(5,233119580923941611470001846863658675473623435471920009853432191333969345818589334365),(5,195480013967135230153040657964904533534987060879403866271872429225440844816754308761),(5,10388644204086227920816953828047428034604731728443248933280074596535842468963201148),(3,364250417292324200797399107529409794995451282322276160234714826826044553475976593408)]
    (by decide +kernel) (by decide) (by decide +kernel)
  have qp : Nat.Prime 364250417292324200797399107529409794995451282322276160234714826826044553475976593409 := prime_of_short_hit (by decide) (by decide) (by decide +kernel) hit
  have bad := no_small_child (q:=364250417292324200797399107529409794995451282322276160234714826826044553475976593409) (c:=5) ok wr eq qp (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)
  exact block_layer hit bad (Nat.coprime_one_right _) dy mult

def group8 : Finset (ℕ×ℕ) := {(273,1)}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem group8_sound {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) : ∀tm∈group8,2^tm.1∣e → tm.2∣e → 2^(tm.1+1)∣e := by
  intro tm mem dy mult
  simp only [group8,Finset.mem_singleton] at mem
  rcases mem with rfl
  simp only at dy mult ⊢
  exact @row64 j e V w ok wr eq dy mult
end OMA.Weight257High607

/- Joint restrictions on the actual companion exponent. -/
namespace OMA.Weight257High607
open Finset
def listed : Finset (ℕ×ℕ) := {(10,59),(10,71),(10,73),(10,79),(10,97),(11,1),(12,1),(13,1),(14,1),(15,1),(16,1),(17,1),(18,1),(19,13),(19,25),(20,1),(21,1),(22,5),(22,11),(23,3),(23,7),(23,25),(23,31),(24,1),(25,3),(25,7),(25,13),(25,17),(25,29),(26,13),(27,5),(27,23),(29,3),(29,29),(29,31),(30,3),(30,7),(30,13),(31,7),(31,13),(31,23),(32,5),(32,9),(32,11),(32,31),(33,9),(33,11),(33,25),(34,3),(35,11),(36,1),(43,1),(45,1),(48,1),(52,1),(91,1),(93,1),(110,1),(118,1),(161,1),(194,1),(205,1),(250,1),(271,1),(273,1),(28,1),(42,1)}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem partition : listed ⊆ group0 ∪ group1 ∪ group2 ∪ group3 ∪ group4 ∪ group5 ∪ group6 ∪ group7 ∪ group8 ∪ {(28,1),(42,1)} := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem listed_layers {j e : ℕ} {V : Finset ℕ} {w : ℕ×ℕ} (ok : Admissible V)
    (wr : w∈records) (eq : Companion j e V w) : ∀tm∈listed,2^tm.1∣e → tm.2∣e → 2^(tm.1+1)∣e := by
  intro tm mem dy mult
  have cases := partition mem
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at cases
  rcases cases with ((((((((h0|h1)|h2)|h3)|h4)|h5)|h6)|h7)|h8)|(rfl|rfl)
  · exact group0_sound ok wr eq tm h0 dy mult
  · exact group1_sound ok wr eq tm h1 dy mult
  · exact group2_sound ok wr eq tm h2 dy mult
  · exact group3_sound ok wr eq tm h3 dy mult
  · exact group4_sound ok wr eq tm h4 dy mult
  · exact group5_sound ok wr eq tm h5 dy mult
  · exact group6_sound ok wr eq tm h6 dy mult
  · exact group7_sound ok wr eq tm h7 dy mult
  · exact group8_sound ok wr eq tm h8 dy mult
  · exact (towers ok wr eq).1 dy
  · exact (towers ok wr eq).2 dy
end OMA.Weight257High607

/- The first dyadic moment of the prime factors of the ordinary 607 companion seed. -/

namespace OMA.Weight257Moment607

open Finset OMA.Weight257High607

abbrev seed (e : ℕ) := (257^e+1)/2

private theorem odd_base {u : ℕ} (hu : Odd u) :
    ∃ k : ℕ, 257^u = 1+256*(2*k+1) := by
  obtain ⟨s, hs⟩ := hu
  have h : (257^(2*s+1))%512 = 257 := by
    have rep : Nat.ModEq 512 ((257^2)^s) 1 := by
      simpa using (show Nat.ModEq 512 (257^2) 1 by decide).pow s
    have eq := rep.mul_right 257
    simpa only [Nat.ModEq, pow_add, pow_mul, pow_one, one_mul,
      show 257 % 512 = 257 by decide] using eq
  have hu' : u=2*s+1 := by omega
  rw [←hu'] at h
  refine ⟨257^u/512, ?_⟩
  have rem := Nat.mod_add_div (257^u) 512
  omega

private theorem lifted_seed {u : ℕ} (hu : Odd u) (t : ℕ) :
    ∃ k : ℕ, 257^(2^t*u) = 1+256*2^t*(2*k+1) := by
  induction t with
  | zero => simpa using odd_base hu
  | succ t ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+64*2^t*(2*k+1)^2, ?_⟩
    rw [show 2^(t+1)*u=(2^t*u)*2 by rw [pow_succ]; ring, pow_mul, h, pow_succ 2 t]
    ring

theorem seed_expansion {u : ℕ} (hu : Odd u) (t : ℕ) :
    ∃ k : ℕ, seed (2^t*u) = 1+2^(t+1)*(64+128*k) := by
  obtain ⟨k,h⟩ := lifted_seed hu t
  refine ⟨k, ?_⟩
  unfold seed
  rw [h, show 1+256*2^t*(2*k+1)+1=(1+2^(t+1)*(64+128*k))*2 by rw [pow_succ]; ring]
  simp

private theorem even_shift (e : ℕ) : 2∣257^e+1 := by
  exact Nat.dvd_iff_mod_eq_zero.mpr (by simp [Nat.add_mod,Nat.pow_mod])

private theorem seed_dvd (e : ℕ) : seed e∣257^e+1 :=
  ⟨2,(Nat.div_mul_cancel (even_shift e)).symm⟩

private theorem seed_odd {u : ℕ} (hu : Odd u) (t : ℕ) : ¬2∣seed (2^t*u) := by
  obtain ⟨k,h⟩ := seed_expansion hu t
  rw [h, pow_succ, show 2^t*2*(64+128*k)=2*(2^t*(64+128*k)) by ring]
  omega

theorem prime_step {u t p : ℕ} (hu : Odd u) (pp : p.Prime)
    (dv : p∣seed (2^t*u)) : 2^(t+1)∣p-1 := by
  have ne : p≠2 := fun h => seed_odd hu t (h ▸ dv)
  exact seed_order pp (by have := pp.two_le; omega) (dvd_mul_right _ _)
    (dv.trans (seed_dvd _))

private theorem list_expansion (b h : ℕ) (bh : b=128*h) (s : List ℕ)
    (pos : ∀p∈s,0<p) (step : ∀p∈s,b∣p-1) :
    ∃k : ℕ, s.prod = 1+b*((s.map fun p => (p-1)/b).sum + 128*k) := by
  let g := fun p : ℕ => (p-1)/b
  induction s with
  | nil => exact ⟨0, by simp⟩
  | cons p s ih =>
    obtain ⟨k,sk⟩ := ih (fun q h => pos q (List.mem_cons_of_mem _ h))
      (fun q h => step q (List.mem_cons_of_mem _ h))
    have pp := pos p List.mem_cons_self
    have dp := step p List.mem_cons_self
    have lp : p=1+b*g p := by
      change p=1+b*((p-1)/b)
      rw [Nat.mul_div_cancel' dp]
      omega
    refine ⟨k + h*g p*((s.map g).sum+128*k), ?_⟩
    change p*s.prod=1+b*(g p+(s.map g).sum+128*_)
    calc
      p*s.prod = (1+b*g p)*(1+b*((s.map g).sum+128*k)) := congrArg₂ (·*·) lp sk
      _ = _ := by rw [bh]; ring

theorem prime_factors_moment {t u : ℕ} (ht : 6≤t) (hu : Odd u) :
    (((seed (2^t*u)).primeFactorsList.map fun p => (p-1)/2^(t+1)).sum)%128=64 := by
  let n := seed (2^t*u)
  let b := 2^(t+1)
  obtain ⟨k,hk⟩ := seed_expansion hu t
  have nz : n≠0 := by change seed (2^t*u)≠0; omega
  obtain ⟨h,hh⟩ : 128∣b := by
    change 2^7∣2^(t+1)
    exact pow_dvd_pow 2 (by omega)
  obtain ⟨d,hd⟩ := list_expansion b h hh n.primeFactorsList
    (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).pos)
    (fun p hp => prime_step hu (Nat.prime_of_mem_primeFactorsList hp)
      (Nat.dvd_of_mem_primeFactorsList hp))
  rw [Nat.prod_primeFactorsList nz] at hd
  have both : b*((n.primeFactorsList.map fun p => (p-1)/b).sum+128*d)=b*(64+128*k) :=
    Nat.add_left_cancel (hd.symm.trans hk)
  have v := Nat.eq_of_mul_eq_mul_left (show 0<b by dsimp [b]; positivity) both
  change ((n.primeFactorsList.map fun p => (p-1)/b).sum)%128=64
  omega

private theorem scalar_small {p : ℕ} (hp : p.Prime) (dp : p∣2*257*4196191) : p≤607 := by
  change p∣(2*257)*(31*223*607) at dp
  simp only [hp.dvd_mul] at dp
  rcases dp with ((d|d)|((d|d)|d)) <;> exact (Nat.le_of_dvd (by decide) d).trans (by decide)

private theorem seed_off_scalar {t u p : ℕ} (ht : 9≤t) (hu : Odd u)
    (hp : p.Prime) (dp : p∣seed (2^t*u)) : ¬p∣2*257*4196191 := by
  have ord := prime_step hu hp dp
  have lb : 2^(t+1)≤p-1 := Nat.le_of_dvd (by have := hp.one_lt; omega) ord
  have bl : 1024≤2^(t+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10≤t+1)
  exact fun h => by have := scalar_small hp h; omega

/- The ordinary companion balance makes the entire odd seed divide the product of its
actual support. This gives squarefreeness before taking the moment. -/
theorem seed_dvd_support {j e t u : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ht : 9≤t) (hu : Odd u) (he : e=2^t*u)
    (wr : w∈records) (eq : Companion j e V w) :
    seed e ∣ ∏p∈V,p := by
  subst e
  have dv : seed (2^t*u)∣2^((257^j).log2+1)*257^(2^t*u-j)*(4196191/w.2)*(∏p∈V,p) := by
    rw [←eq]
    exact ((seed_dvd _).mul_right _).mul_right _
  refine Nat.Coprime.dvd_of_dvd_mul_left ?_ dv
  refine Nat.coprime_of_dvd fun p pp sp d => ?_
  have off := seed_off_scalar ht hu pp sp
  rcases pp.dvd_mul.mp d with b|g
  · rcases pp.dvd_mul.mp b with d|d
    · exact off ((pp.dvd_of_dvd_pow d).trans (by decide : 2∣2*257*4196191))
    · exact off ((pp.dvd_of_dvd_pow d).trans (by decide : 257∣2*257*4196191))
  · have row : ∀x∈records,4196191/x.2∣4196191 := by decide +kernel
    exact off ((g.trans (row w wr)).trans (by decide : 4196191∣2*257*4196191))

/- Admissible companion balances have a squarefree odd seed. Its distinct prime
divisors are actual members of V and their normalized offsets sum to 64 modulo 128. -/
theorem companion_moment {j e t u : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ht : 9≤t) (hu : Odd u) (he : e=2^t*u)
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w) :
    Squarefree (seed e) ∧
      (seed e).primeFactors = V.filter (fun p => p∣seed e) ∧
      (∏p∈V.filter (fun p => p∣seed e),p)=seed e ∧
      (∀p∈V.filter (fun p => p∣seed e), 2^(t+1)∣p-1) ∧
      (∑p∈V.filter (fun p => p∣seed e), (p-1)/2^(t+1))%128=64 := by
  subst e
  let n := seed (2^t*u)
  have ds : n∣∏p∈V,p := seed_dvd_support ht hu rfl wr eq
  have whole : Squarefree (∏p∈V,p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p pm q qm ne
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (ok p pm).2.1 (ok q qm).2.1).mpr ne)
    · intro p pm
      exact (ok p pm).2.1.prime.squarefree
  have sq : Squarefree n := whole.squarefree_of_dvd ds
  have support : n.primeFactors=V.filter (fun p => p∣n) := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero sq.ne_zero, Finset.mem_filter]
    constructor
    · rintro ⟨pp,dp⟩
      exact ⟨lift_seed ok wr eq pp (seed_off_scalar ht hu pp dp) (dp.trans (seed_dvd _)),dp⟩
    · rintro ⟨pm,dp⟩
      exact ⟨(ok p pm).2.1,dp⟩
  refine ⟨sq,support,?_,?_,?_⟩
  · rw [←support]
    exact Nat.prod_primeFactors_of_squarefree sq
  · intro p pm
    obtain ⟨pv,dv⟩ := Finset.mem_filter.mp pm
    exact prime_step hu (ok p pv).2.1 dv
  · rw [←support,←Nat.toFinset_factors,List.sum_toFinset _ sq.nodup_primeFactorsList]
    exact prime_factors_moment (by omega) hu

/- The valuation of the odd seed minus one is exact for every dyadic layer. -/
theorem seed_valuation {t u : ℕ} (hu : Odd u) :
    (seed (2^t*u)-1).factorization 2=t+7 := by
  obtain ⟨k,form⟩ := seed_expansion hu t
  have exactForm : seed (2^t*u)-1=2^(t+7)*(1+2*k) := by
    rw [form,Nat.add_sub_cancel_left]
    rw [pow_add,pow_succ]
    ring
  have nz : seed (2^t*u)-1≠0 := by rw [exactForm]; positivity
  have low := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp
    (show 2^(t+7)∣seed (2^t*u)-1 from ⟨1+2*k,exactForm⟩)
  have upper : ¬2^(t+8)∣seed (2^t*u)-1 := by
    rw [exactForm,show t+8=(t+7)+1 by omega,pow_succ]
    intro dv
    have f := (Nat.mul_dvd_mul_iff_left (by positivity : 0<2^(t+7))).mp dv
    omega
  rw [Nat.prime_two.pow_dvd_iff_le_factorization nz] at upper
  omega

private theorem sum_divisible (q : ℕ) (s : List ℕ) (h : ∀x∈s,q∣x) : q∣s.sum := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    exact Nat.dvd_add (h x List.mem_cons_self) (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem pure_prime_valuation {t : ℕ} (ht : 6≤t) :
    ∃p, p.Prime ∧ p∣seed (2^t) ∧ t+1≤(p-1).factorization 2 ∧
       (p-1).factorization 2≤t+7 := by
  let n := seed (2^t*1)
  let b := 2^(t+1)
  have moment := prime_factors_moment (u:=1) ht (by decide)
  change ((n.primeFactorsList.map fun p => (p-1)/b).sum)%128=64 at moment
  have exists_mem : ∃p∈n.primeFactorsList,¬2^(t+8)∣p-1 := by
    by_contra! all
    have dv : 128∣(n.primeFactorsList.map fun p => (p-1)/b).sum := by
      apply sum_divisible
      intro a am
      obtain ⟨p,pm,rfl⟩ := List.mem_map.mp am
      obtain ⟨c,h⟩ := all p pm
      have h' : p-1=b*(128*c) := by
        rw [h,show t+8=(t+1)+7 by omega,pow_add]; change b*128*c=b*(128*c); ring
      rw [h',Nat.mul_div_cancel_left _ (by dsimp [b]; positivity)]
      exact dvd_mul_right _ _
    have := Nat.dvd_iff_mod_eq_zero.mp dv
    omega
  obtain ⟨p,pm,upper⟩ := exists_mem
  have pp := Nat.prime_of_mem_primeFactorsList pm
  have pn := Nat.dvd_of_mem_primeFactorsList pm
  have nz : p-1≠0 := by have := pp.one_lt; omega
  have low := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp
    (prime_step (t:=t) (u:=1) (by decide) pp pn)
  rw [Nat.prime_two.pow_dvd_iff_le_factorization nz] at upper
  exact ⟨p,pp,by simpa [n] using pn,low,by omega⟩

private theorem pure_order {p t : ℕ} (pp : p.Prime) (big : 2<p)
    (dv : p∣257^(2^t)+1) : orderOf (257 : ZMod p)=2^(t+1) := by
  let : Fact p.Prime := ⟨pp⟩
  let : Fact (2<p) := ⟨big⟩
  have z := (ZMod.natCast_eq_zero_iff (257^(2^t)+1) p).mpr dv
  push_cast at z
  have half : (257 : ZMod p)^(2^t)=-1 := eq_neg_of_add_eq_zero_left z
  apply orderOf_eq_prime_pow
  · rw [half]
    exact ZMod.neg_one_ne_one
  · rw [pow_succ 2,pow_mul,half]
    norm_num

theorem pure_seed_dvd {u : ℕ} (hu : Odd u) (t : ℕ) : seed (2^t)∣seed (2^t*u) := by
  have dv : 257^(2^t)+1∣257^(2^t*u)+1 := by
    rw [pow_mul]
    simpa using hu.nat_add_dvd_pow_add_pow (257^(2^t)) 1
  obtain ⟨k,r⟩ := dv
  have twice (e : ℕ) : seed e*2=257^e+1 := Nat.div_mul_cancel (even_shift e)
  refine ⟨k,Nat.eq_of_mul_eq_mul_right (by decide : 0<2) ?_⟩
  rw [twice,r,←twice]
  ring

/- Even for composite odd coindex there is an actual V-prime on the pure dyadic
layer, with exact order and at most six further powers of two in p-1. -/
theorem pure_companion_prime {j e t u : ℕ} {V : Finset ℕ} {w : ℕ×ℕ}
    (ht : 9≤t) (hu : Odd u) (he : e=2^t*u)
    (ok : Admissible V) (wr : w∈records) (eq : Companion j e V w) :
    ∃p∈V, p.Prime ∧ p∣seed (2^t) ∧ p∣seed e ∧
        orderOf (257 : ZMod p)=2^(t+1) ∧
        t+1≤padicValNat 2 (p-1) ∧ padicValNat 2 (p-1)≤t+7 := by
  subst e
  obtain ⟨p,pp,dp,lo,hi⟩ := pure_prime_valuation (by omega : 6≤t)
  have pn := dp.trans (pure_seed_dvd hu t)
  have pv := lift_seed ok wr eq pp (seed_off_scalar ht hu pp pn) (pn.trans (seed_dvd _))
  have big : 2<p := by have := (ok p pv).1; omega
  rw [Nat.factorization_def _ Nat.prime_two] at lo hi
  exact ⟨p,pv,pp,dp,pn,pure_order pp big (dp.trans (seed_dvd _)),lo,hi⟩

end OMA.Weight257Moment607

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1_H4_R1.H2 := by
  intro j e V w ok wr eq
  constructor
  · exact OMA.Weight257High607.listed_layers ok wr eq
  · intro t u ht hu he
    obtain ⟨sq,_,product,divides,moment⟩ := OMA.Weight257Moment607.companion_moment ht hu he ok wr eq
    obtain ⟨p,mp,_,pure,actual,ord,low,high⟩ := OMA.Weight257Moment607.pure_companion_prime ht hu he ok wr eq
    exact ⟨sq,product,divides,moment,p,Finset.mem_filter.mpr ⟨mp,actual⟩,pure,ord,low,high⟩
