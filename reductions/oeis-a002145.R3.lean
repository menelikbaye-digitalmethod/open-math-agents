import OMAStatements.S_oeis_a002145
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace OMA.R_oeis_a002145_R3

open OMA.S_oeis_a002145

theorem prime_of_factorial_coprime {p K : ℕ} (hp : 2 ≤ p) (h : p < (K+1)^2)
    (hc : p.Coprime K.factorial) : p.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hp, fun m hm hs hd => ?_⟩
  have hs' : p.sqrt < K+1 := Nat.sqrt_lt.mpr (by simpa [sq] using h)
  have := Nat.eq_one_of_dvd_coprimes hc hd (Nat.dvd_factorial (by omega) (by omega))
  omega

set_option maxRecDepth 10000 in
/-- Base-64 digit k is the index j of a prime 4j+1 for the input 4k+66. -/
theorem binary_block {e : ℕ} (he : e % 4 = 2) (hl : 66 ≤ e) (hu : e ≤ 2400) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r % 4 = 1 ∧ s % 4 = 1 ∧ e = r+s := by
  let code : ℕ := 1023229269461555578881397467786474295455574017191938438925508429705031017122146251489462322035491730494161939537513258986495628258005405212229765997485752772367953703319701041304725799338116883867427803679235460499738662472583091131412603752669456921806176160706096746949610805779749027065766692762605655893937817722494054907854511542320832745363991306783041370097648630317149219500143903876536632132255292689728761275135648409495281265312591745910001205542206822710555161969985731786066991208385963494693971821013553757714470020308519731020779431609180083669267361011797957901771497364818165570060072972697849500170644907418413583013972417028403788829105127437452959441786914145089316395779531271548082502292250520326510167674566805185435221046466655237402808907183564928322828450726285209616273406207146094810841270728807222581753565973668639607159513075282417101135111011458352146689667952384430851928580330901835668136288428613963519229281003470590834802400420275115706273420195196905165496793213460968824517474566415178703119679348160733251138498817
  let r (k : ℕ) := 4 * ((code / 64^k)%64) + 1
  let small (x : ℕ) := if x ≤ 49 then decide x.Prime else x.gcd (Nat.factorial 49) == 1
  have sound {x : ℕ} (h : small x = true) (hx : x < 2500) : x.Prime := by
    dsimp [small] at h
    split at h
    · exact of_decide_eq_true h
    · exact prime_of_factorial_coprime (K:=49) (by omega) hx (by simpa using h)
  have cert : (List.range 584).all (fun k =>
      small (r k) && small (4*k+66-r k)) = true := by decide +kernel
  let k := (e-66)/4
  have hk : k ∈ List.range 584 := List.mem_range.mpr (by dsimp [k]; omega)
  have heq : 4*k+66=e := by dsimp [k]; omega
  have pair : small (r k) = true ∧ small (4*k+66-r k) = true := by
    simpa using List.all_eq_true.mp cert k hk
  rw [heq] at pair
  have hrle : r k ≤ 253 := by dsimp [r]; omega
  have hrp := sound pair.1 (by omega)
  have hsp := sound pair.2 (by omega)
  have hr : r k % 4 = 1 := by dsimp [r]; omega
  have := hsp.two_le
  exact ⟨r k, e-r k, hrp, hsp, hr, by omega, by omega⟩

set_option maxRecDepth 10000 in
/-- Base-64 digit k gives the offset index for the prime just below 2048(k+1). -/
theorem ladder_certificate (i : Fin 513) (hi : 0 < i.val) : ∃ j : Fin 33,
    (2048*i.val-(67+4*j.val)).Prime := by
  let code : ℕ := 1729004889981474957897681856666906640018386032087421870023253189936585958244289380533193918243721417135383750725545870864227304625490830414236034990195473522013726278053970226970761456904584535952222978847162453285063417031622815853293650036306527495293695273273815135596366778573260328034673019055217136460505922623908964570133677815981638520737670571103376874694139748991391873468593222643203005410263527335820030974912118803590401819834684769334272249879448100425739465343323699674945314856773066995451187588841863675360084817467551134237237825052159233551751024820161417728051381353067410690056414586256185609629537361896383435059435788158614836100383210011493178909134137800745075931219731116874928926682620789214917957835499094044906603858772249933965658781244179980228899572275517969797110141496835321147681335012160488315309835547678127469392843922732251818571757623202939986861515160220657332177357469205862384406658
  let j (k : ℕ) := (code / 64^k)%64
  let q (k : ℕ) := 2048*(k+1)-(67+4*j k)
  let wheel := (1024:ℕ).factorial
  have cert : (List.range 512).all (fun k =>
      decide (j k < 33 ∧ (q k).gcd wheel = 1)) = true := by decide +kernel
  let k := i.val-1
  have hki : k+1=i.val := by dsimp [k]; omega
  have hk : k ∈ List.range 512 := List.mem_range.mpr (by dsimp [k]; have := i.isLt; omega)
  obtain ⟨hj,hc⟩ := of_decide_eq_true (List.all_eq_true.mp cert k hk)
  have hprime : (q k).Prime := by
    apply prime_of_factorial_coprime (K:=1024)
    · dsimp [q]; omega
    · dsimp [q]; have := i.isLt; omega
    · change (q k).gcd (Nat.factorial 1024) = 1
      exact hc
  exact ⟨⟨j k,hj⟩,by simpa only [q,hki] using hprime⟩

/-- Consecutive blocks use a single prime as their first summand. -/
theorem finite_coverage {n : ℕ} (hn : n % 4 = 3) (hl : 23 ≤ n) (hu : n ≤ 1048576) :
    SumOfThreePrimesOneModFour n := by
  have extend {q : ℕ} (hq : q.Prime) (h1 : q%4=1) (hle : q+66 ≤ n)
      (hhi : n ≤ q+2400) : SumOfThreePrimesOneModFour n := by
    obtain ⟨r,s,hr,hs,hr1,hs1,he⟩ := binary_block (e:=n-q) (by omega) (by omega) (by omega)
    exact ⟨q,r,s,hq,hr,hs,h1,hr1,hs1,by omega⟩
  by_cases tiny : n < 71
  · have table : ∀ k : Fin 18, 5 ≤ k.val → ∃ i j : Fin 10,
        (4*i.val+1).Prime ∧ (4*j.val+1).Prime ∧
        (4*k.val+3-(4*i.val+1 + (4*j.val+1))).Prime := by decide +kernel
    obtain ⟨i,j,hi,hj,hs⟩ := table ⟨n/4,by omega⟩ (show 5 ≤ n/4 by omega)
    change (4*(n/4)+3-(4*i.val+1 + (4*j.val+1))).Prime at hs
    rw [show 4*(n/4)+3=n by omega] at hs
    have := hs.two_le
    exact ⟨_,_,_,hi,hj,hs,by omega,by omega,by omega,by omega⟩
  by_cases first : n < 2048
  · exact extend (q:=5) (by decide) (by decide) (by omega) (by omega)
  let i : Fin 513 := ⟨n/2048,by omega⟩
  obtain ⟨j,hq⟩ := ladder_certificate i (by dsimp [i]; omega)
  have hj := j.isLt
  have hi : i.val = n/2048 := rfl
  exact extend hq (by omega) (by omega) (by omega)

open Finset

/-- Rotating the three coordinates makes their character sums equal. -/
theorem rotate_sum {α : Type*} (s : Finset (α × α × α))
    (cycle : ∀ x y z, (x,y,z) ∈ s → (y,z,x) ∈ s)
    (f : α × α × α → ℤ) :
    (∑ t ∈ s, f (t.2.1,t.2.2,t.1)) = ∑ t ∈ s, f t := by
  apply sum_nbij' (fun t : α × α × α => (t.2.1,t.2.2,t.1))
    (fun t : α × α × α => (t.2.2,t.1,t.2.1))
  · exact fun ⟨x,y,z⟩ ht => cycle x y z ht
  · exact fun ⟨x,y,z⟩ ht => cycle y z x (cycle x y z ht)
  · intros; rfl
  · intros; rfl
  · intros; rfl

/-- For ordered odd triples summing to 3 mod 4, four times the all-1 count
    is the ordinary count plus three times the first-coordinate character sum. -/
theorem character_identity {n : ℕ} (hn : n%4=3)
    (s : Finset (Fin (n+1) × Fin (n+1) × Fin (n+1)))
    (cycle : ∀ x y z, (x,y,z) ∈ s → (y,z,x) ∈ s)
    (valid : ∀ t ∈ s, t.1.val%2=1 ∧ t.2.1.val%2=1 ∧ t.2.2.val%2=1 ∧
      t.1.val+t.2.1.val+t.2.2.val=n) :
    4 * ((s.filter fun t => t.1.val%4=1 ∧ t.2.1.val%4=1 ∧ t.2.2.val%4=1).card : ℤ)
      = s.card + 3*(∑ t ∈ s, if t.1.val%4=1 then (1:ℤ) else -1) := by
  let c (x : Fin (n+1)) : ℤ := if x.val%4=1 then 1 else -1
  let good (t : Fin (n+1) × Fin (n+1) × Fin (n+1)) :=
    t.1.val%4=1 ∧ t.2.1.val%4=1 ∧ t.2.2.val%4=1
  have point (t) (ht : t ∈ s) :
      (if good t then (4:ℤ) else 0) = 1+c t.1+c t.2.1+c t.2.2 := by
    obtain ⟨hx,hy,hz,htot⟩ := valid t ht
    dsimp [good,c]
    split_ifs <;> omega
  have hsum := Finset.sum_congr rfl point
  have hy := rotate_sum s cycle (fun t => c t.1)
  have hz := rotate_sum s cycle (fun t => c t.2.1)
  simp only at hy hz
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_ite] at hsum
  change 4 * ((s.filter good).card : ℤ) = _ + 3*(∑ t ∈ s, c t.1)
  linarith only [hsum,hy,hz]

/-- Quantitative unrestricted ternary Goldbach for ordered odd-prime summands. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p%4=3 → 1048576 < p →
  let triples := (Finset.univ : Finset (Fin (p+1) × Fin (p+1) × Fin (p+1))).filter fun t =>
    t.1.val.Prime ∧ t.2.1.val.Prime ∧ t.2.2.val.Prime ∧
    t.1.val%2=1 ∧ t.2.1.val%2=1 ∧ t.2.2.val%2=1 ∧ t.1.val+t.2.1.val+t.2.2.val=p
  p^2 / (p.log2+1)^3 < triples.card

/-- One-sided cancellation of the mod-four character on the first summand. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p%4=3 → 1048576 < p →
  let triples := (Finset.univ : Finset (Fin (p+1) × Fin (p+1) × Fin (p+1))).filter fun t =>
    t.1.val.Prime ∧ t.2.1.val.Prime ∧ t.2.2.val.Prime ∧
    t.1.val%2=1 ∧ t.2.1.val%2=1 ∧ t.2.2.val%2=1 ∧ t.1.val+t.2.1.val+t.2.2.val=p
  (0 : ℤ) ≤ ((p^2 / (p.log2+1)^3 : ℕ) : ℤ) +
    3 * (∑ t ∈ triples, if t.1.val%4=1 then (1:ℤ) else -1)

theorem large_case (ordinary : H1) (bias : H2) {p : ℕ}
    (hp : p.Prime) (h4 : p%4=3) (hlarge : 1048576<p) :
    OMA.S_oeis_a002145.SumOfThreePrimesOneModFour p := by
  let triples := (Finset.univ : Finset (Fin (p+1) × Fin (p+1) × Fin (p+1))).filter fun t =>
    t.1.val.Prime ∧ t.2.1.val.Prime ∧ t.2.2.val.Prime ∧
    t.1.val%2=1 ∧ t.2.1.val%2=1 ∧ t.2.2.val%2=1 ∧ t.1.val+t.2.1.val+t.2.2.val=p
  have mem (x y z : Fin (p+1)) : (x,y,z) ∈ triples ↔ x.val.Prime ∧ y.val.Prime ∧
      z.val.Prime ∧ x.val%2=1 ∧ y.val%2=1 ∧ z.val%2=1 ∧ x.val+y.val+z.val=p := by
    simp [triples]
  have cycle (x y z) (h : (x,y,z) ∈ triples) : (y,z,x) ∈ triples := by
    obtain ⟨hx,hy,hz,hx',hy',hz',ht⟩ := (mem x y z).mp h
    exact (mem y z x).mpr ⟨hy,hz,hx,hy',hz',hx',by omega⟩
  have iden := character_identity h4 triples cycle
    (fun ⟨x,y,z⟩ ht => ((mem x y z).mp ht).2.2.2)
  let allOne := triples.filter fun t => t.1.val%4=1 ∧ t.2.1.val%4=1 ∧ t.2.2.val%4=1
  let threshold := p^2 / (p.log2+1)^3
  let signed := ∑ t ∈ triples, if t.1.val%4=1 then (1:ℤ) else -1
  change 4*(allOne.card : ℤ) = triples.card + 3*signed at iden
  have low : threshold < triples.card := ordinary p hp h4 hlarge
  have error : (0 : ℤ) ≤ threshold + 3*signed := bias p hp h4 hlarge
  have positive : 0 < allOne.card := by omega
  obtain ⟨⟨x,y,z⟩,ht⟩ := Finset.card_pos.mp positive
  obtain ⟨hmem,hx,hy,hz⟩ := Finset.mem_filter.mp ht
  obtain ⟨hx',hy',hz',_,_,_,heq⟩ := (mem x y z).mp hmem
  exact ⟨x.val,y.val,z.val,hx',hy',hz',hx,hy,hz,heq.symm⟩


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002145.main := by
  intro ordinary bias n hn
  let P : ℕ → Prop := fun p => p.Prime ∧ p%4=3
  have hinf : (Set.ofPred P).Infinite := by
    simpa [P, Set.ofPred, Nat.ModEq] using
      Nat.infinite_setOfPred_prime_and_modEq (q:=4) (a:=3) (by decide) (by decide)
  let p := Nat.nth P n
  have hp : p.Prime ∧ p%4=3 := Nat.nth_mem_of_infinite hinf n
  have initial_count : Nat.count (fun p => p.Prime ∧ p%4=3) 23 = 4 := by decide +kernel
  have hl : 23 ≤ p := (Nat.count_le_iff_le_nth hinf).mp (by simpa [P,initial_count] using hn)
  change SumOfThreePrimesOneModFour p
  by_cases h : p ≤ 1048576
  · exact finite_coverage hp.2 hl h
  · exact large_case ordinary bias hp.1 hp.2 (by omega)

end OMA.R_oeis_a002145_R3
