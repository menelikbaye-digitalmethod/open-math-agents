import OMAStatements.S_oeis_a073942

/-!
# A lower bound on the ranks of unit gaps in the Klarner–Rado orbit

STATUS: NEW. For infinitely many positive j, the upper endpoint of the jth unit gap
has rank greater than 4.005j. This disproves the registered interval for Cloitre’s
proposed limiting slope. The existence of a slope remains open.

The two-map orbit gives explicit pairs. All additional unit gaps have the much
more restricted form 27t+13, with t an orbit member equal to 1 modulo eight (apart
from the initial gap). A finite check of ten outer letters bounds their number.
The resulting contraction contradicts growth from distinct words of equal slope.
Cloitre’s question: https://oeis.org/A073942. The equal-slope counting method
appears in Shamazov and Talambutsa, https://arxiv.org/abs/2507.06875.
-/

namespace KlarnerOrbit
open OMA.S_oeis_a073942

inductive Reach : ℕ → Prop
  | one : Reach 1
  | left {n} : Reach n → Reach (2*n+1)
  | right {n} : Reach n → Reach (3*n+1)

def term (i : ℕ) := (pending i).min.getD 0

theorem nonempty (n : ℕ) : (pending n).Nonempty := by
  cases n <;> simp [pending]

theorem term_eq (n : ℕ) : term n = (pending n).min' (nonempty n) := by
  unfold term
  rw [← Finset.coe_min' (nonempty n)]
  rfl

theorem term_mem (n : ℕ) : term n ∈ pending n := term_eq n ▸ Finset.min'_mem _ _

theorem term_le {n z : ℕ} (hz : z ∈ pending n) : term n ≤ z := by
  rw [term_eq]; exact Finset.min'_le _ _ hz

theorem pending_succ (n : ℕ) : pending (n+1) =
    insert (2*term n+1) (insert (3*term n+1) ((pending n).erase (term n))) := rfl

theorem term_lt (n : ℕ) : term n < term (n+1) := by
  have h := term_mem (n+1)
  rw [pending_succ] at h
  simp only [Finset.mem_insert,Finset.mem_erase] at h
  rcases h with h|h|⟨h,hz⟩ <;> first | omega | exact lt_of_le_of_ne (term_le hz) (Ne.symm h)

theorem increasing : StrictMono term := strictMono_nat_of_lt_succ term_lt

theorem inside {n z : ℕ} (h : z ∈ pending n) : Reach z := by
  induction n generalizing z with
  | zero =>
    have : z = 1 := by simpa [pending] using h
    exact this ▸ Reach.one
  | succ n ih =>
    rw [pending_succ] at h
    simp only [Finset.mem_insert,Finset.mem_erase] at h
    rcases h with rfl|rfl|⟨_,hz⟩
    · exact .left (ih (term_mem n))
    · exact .right (ih (term_mem n))
    · exact ih hz

theorem eventually_emitted {n z : ℕ} (hz : z ∈ pending n) :
    ∃ j, n ≤ j ∧ term j = z := by
  by_contra! never
  have stay (d : ℕ) : z ∈ pending (n+d) := by
    induction d with
    | zero => simpa using hz
    | succ d ih =>
      rw [← Nat.add_assoc, pending_succ]
      exact Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <| Finset.mem_erase.mpr
        ⟨(never (n+d) (by omega)).symm, ih⟩
  have le := term_le (stay (z+1))
  have ge : n+(z+1) ≤ term (n+(z+1)) := increasing.id_le _
  omega

theorem occurs {z : ℕ} : Reach z ↔ ∃ i, term i = z := by
  constructor
  · intro hz
    induction hz with
    | one => exact ⟨0,rfl⟩
    | @left n _ ih =>
      obtain ⟨i,rfl⟩ := ih
      obtain ⟨j,_,e⟩ := eventually_emitted (n:=i+1)
        (z:=2*term i+1) (by rw [pending_succ]; simp)
      exact ⟨j,e⟩
    | @right n _ ih =>
      obtain ⟨i,rfl⟩ := ih
      obtain ⟨j,_,e⟩ := eventually_emitted (n:=i+1)
        (z:=3*term i+1) (by rw [pending_succ]; simp)
      exact ⟨j,e⟩
  · rintro ⟨i,rfl⟩
    exact inside (term_mem i)

theorem source_term (i : ℕ) : klarnerRado (i+1) = term i := by
  simp [klarnerRado,term]

theorem infinite : (Set.ofPred Reach).Infinite := by
  have he : Set.ofPred Reach = Set.range term := Set.ext (fun _ => occurs)
  rw [he]; exact Set.infinite_range_of_injective increasing.injective

open scoped Classical

noncomputable def K (X : ℕ) := Nat.count Reach (X+1)
noncomputable def U (X : ℕ) := Nat.count (fun z => Reach z ∧ Reach (z-1)) (X+1)

theorem term_nth (i : ℕ) : term i = Nat.nth Reach i := by
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn term
  · intro z hz
    obtain ⟨k,rfl⟩ := occurs.mp hz
    exact ⟨k,fun hf => (infinite hf).elim,rfl⟩
  · exact fun k _ => occurs.mpr ⟨k,rfl⟩
  · exact increasing.strictMonoOn _
  · exact fun hf => (infinite hf).elim

theorem rank_term (i : ℕ) : K (term i) = i+1 := by
  rw [K,term_nth]; exact Nat.count_nth_succ_of_infinite infinite i

theorem nth_rank {z : ℕ} (hz : Reach z) : term (Nat.count Reach z) = z := by
  rw [term_nth,Nat.nth_count hz]

theorem next_index {i z : ℕ} (hz' : Reach (z+1)) (eq : term i=z) :
    term (i+1)=z+1 := by
  obtain ⟨j,hj⟩ := occurs.mp hz'
  have lt : i<j := increasing.lt_iff_lt.mp (by omega)
  have le := increasing.monotone (show i+1≤j by omega)
  have lo := term_lt i
  omega

end KlarnerOrbit

namespace KlarnerOrbit
open OMA.S_oeis_a073942 Filter
open scoped Classical Topology

theorem pos {n : ℕ} (hn : Reach n) : 0<n := by cases hn <;> omega

theorem K_mono : Monotone K := fun _ _ h => Nat.count_monotone Reach (by omega)

theorem gap_at {z : ℕ} (hn : Reach (z+1)) : unitGap (K z+1) ↔ Reach z := by
  have hi : term (K z) = z+1 := nth_rank hn
  generalize hh : K z = i at *
  cases i with
  | zero =>
    have hfirst : term 0 = 1 := rfl
    have hz : z=0 := by omega
    subst z
    constructor
    · rintro ⟨h,_⟩; omega
    · intro h; have := pos h; omega
  | succ i =>
    rw [unitGap, source_term, Nat.add_sub_cancel, source_term]
    constructor
    · rintro ⟨_,h⟩
      exact occurs.mpr ⟨i,by omega⟩
    · intro h
      obtain ⟨j,hj⟩ := occurs.mp h
      have := next_index hn hj
      have eq : j+1=i+1 := increasing.injective (by omega)
      have eji : j=i := by omega
      subst j
      exact ⟨by omega,by omega⟩

theorem count_gaps (X : ℕ) : Nat.count unitGap (K X+1)=U X := by
  induction X with
  | zero =>
    have no : ¬Reach 0 := fun h => (pos h).false
    simp [K,U,Nat.count_succ,no,unitGap]
  | succ X ih =>
    have step : K (X+1) = K X + (if Reach (X+1) then 1 else 0) := Nat.count_succ _ _
    have su : U (X+1) = U X + (if Reach (X+1) ∧ Reach X then 1 else 0) := by
      unfold U
      rw [Nat.count_succ]; simp
    rw [step,su]
    by_cases h : Reach (X+1)
    · rw [if_pos h, Nat.count_succ (p:=unitGap) (K X+1), gap_at h,ih]
      simp [h]
    · simp [h,ih]

theorem infinite_gaps : (Set.ofPred unitGap).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  let z := term b
  have hz : Reach z := inside (term_mem b)
  have h1 : Reach (6*z+3) := by convert Reach.left (Reach.right hz) using 1; omega
  have h2 : Reach (6*z+3+1) := by convert Reach.right (Reach.left hz) using 1; omega
  have hzb : b+1=K z := (rank_term b).symm
  have hle := K_mono (show z≤6*z+3 by omega)
  exact ⟨K (6*z+3)+1,(gap_at h2).mpr h1,by omega⟩

theorem rank_before_next_gap (X : ℕ) : K X+1 ≤ a (U X+1) := by
  change K X+1 ≤ Nat.nth unitGap (U X+1-1)
  rw [Nat.add_sub_cancel,←count_gaps]
  exact Nat.le_nth_count infinite_gaps _

theorem counting_of_limit {c d : ℝ} (h : Tendsto (fun n : ℕ => (a n : ℝ)/n)
    atTop (𝓝 c)) (hd : c<d) (dpos : 0≤d) :
    ∃ C : ℝ, ∀ X : ℕ, (K X : ℝ) ≤ d*(U X : ℝ)+C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually_lt_const hd)
  refine ⟨(a (N+1) : ℝ)+d, fun X => ?_⟩
  have hh : (K X:ℝ) ≤ a (U X+1) := by exact_mod_cast (Nat.le_succ _).trans (rank_before_next_gap X)
  by_cases hbig : N≤U X+1
  · have hpos : (0:ℝ)<(U X+1:ℕ) := by positivity
    have est := (div_lt_iff₀ hpos).mp (hN _ hbig)
    push_cast at est
    have : (0:ℝ)≤a (N+1) := by positivity
    linarith
  · have small : a (U X+1) ≤ a (N+1) := by
      apply Nat.nth_monotone infinite_gaps
      omega
    have small' : (a (U X+1):ℝ) ≤ a (N+1) := by exact_mod_cast small
    have := mul_nonneg dpos (Nat.cast_nonneg (α:=ℝ) (U X))
    linarith

end KlarnerOrbit

namespace KlarnerOrbit
open Finset
noncomputable section
open scoped Classical

theorem predecessor {z : ℕ} (h : Reach z) :
    z=1 ∨ (∃ p, Reach p ∧ z=2*p+1) ∨ ∃ p, Reach p ∧ z=3*p+1 := by
  cases h with
  | one => exact Or.inl rfl
  | left h => exact Or.inr (Or.inl ⟨_,h,rfl⟩)
  | right h => exact Or.inr (Or.inr ⟨_,h,rfl⟩)

theorem reach_mod {z : ℕ} (h : Reach z) :
    0 < z ∧ z % 3 ≠ 2 ∧ (z % 2 = 0 → z % 6 = 4) := by
  induction h with
  | one => decide
  | left _ ih => omega
  | right _ ih => omega

theorem shape_of_pair {z : ℕ} (upper : Reach z) (lower : Reach (z-1)) :
    z=4 ∨ (∃ m, Reach m ∧ z=6*m+4) ∨
      ∃ t, Reach t ∧ t%8=1 ∧ z=27*t+13 := by
  have hu := reach_mod upper
  have hl := reach_mod lower
  have edge : z%6 = 4 := by omega
  obtain ⟨a,ha,ea⟩ : ∃ a, Reach a ∧ z-1=2*a+1 := by
    rcases predecessor lower with h|h|⟨p,hp,h⟩
    · omega
    · exact h
    · omega
  obtain ⟨b,hb,eb⟩ : ∃ b, Reach b ∧ z=3*b+1 := by
    rcases predecessor upper with h|⟨p,hp,h⟩|h
    · omega
    · omega
    · exact h
  let m := (z-4)/6
  have ez : z=6*m+4 := by dsimp [m]; omega
  have ea' : a=3*m+1 := by omega
  have eb' : b=2*m+1 := by omega
  by_cases e : m=0
  · exact Or.inl (by omega)
  by_cases h : Reach m
  · exact Or.inr <| Or.inl ⟨m,h,ez⟩
  obtain ⟨v,hv,ev⟩ : ∃ v, Reach v ∧ a=2*v+1 := by
    rcases predecessor ha with h1|h1|⟨p,hp,h1⟩
    · omega
    · exact h1
    · exact (h ((show p=m by omega) ▸ hp)).elim
  obtain ⟨w,hw,ew⟩ : ∃ w, Reach w ∧ b=3*w+1 := by
    rcases predecessor hb with h1|⟨p,hp,h1⟩|h1
    · omega
    · exact (h ((show p=m by omega) ▸ hp)).elim
    · exact h1
  have vp := reach_mod hv
  have wp := reach_mod hw
  obtain ⟨t,ht,et⟩ : ∃ t, Reach t ∧ w=3*t+1 := by
    rcases predecessor hw with h1|⟨p,hp,h1⟩|h1
    · omega
    · omega
    · exact h1
  exact Or.inr <| Or.inr ⟨t,ht,by omega,by omega⟩

noncomputable def K1 (X : ℕ) := Nat.count (fun z => Reach z ∧ z%8=1) (X+1)

theorem pair_count_cover (X : ℕ) : U X ≤ 1 + K (X/6) + K1 (X/27) := by
  classical
  let S := (range (X/6+1)).filter Reach
  let T := (range (X/27+1)).filter (fun t => Reach t ∧ t%8=1)
  let E := (range (X+1)).filter (fun z => Reach z ∧ Reach (z-1))
  let F := S.image (fun m => 6*m+4)
  let G := T.image (fun t => 27*t+13)
  have subs : E ⊆ insert 4 (F ∪ G) := by
    intro z hz
    obtain ⟨hx,hu,hl⟩ := mem_filter.mp hz
    have hle := mem_range.mp hx
    rcases shape_of_pair hu hl with h|⟨m,hm,h⟩|⟨t,ht,hr,h⟩
    · simp [h]
    · exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr
        ⟨m,mem_filter.mpr ⟨mem_range.mpr (by omega),hm⟩,h.symm⟩))
    · exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr
        ⟨t,mem_filter.mpr ⟨mem_range.mpr (by omega),ht,hr⟩,h.symm⟩))
  have c1 := card_le_card subs
  have c2 := card_insert_le 4 (F ∪ G)
  have c3 := card_union_le F G
  have c4 : F.card ≤ S.card := card_image_le
  have c5 : G.card ≤ T.card := card_image_le
  rw [U,K,K1]
  simp only [Nat.count_eq_card_filter_range]
  change E.card ≤ 1+S.card+T.card
  omega

end
end KlarnerOrbit

namespace KlarnerGrowth
open Finset
open scoped BigOperators

/-- Right composition of the affine map ax+b with kx+1. -/
def next (k : ℕ) (q : ℕ × ℕ) : ℕ × ℕ := (k*q.1,q.1+q.2)

def layer : ℕ → Finset (ℕ × ℕ)
  | 0 => {(2,1)}
  | n+1 => ((layer n).image (next 2)) ∪ ((layer n).image (next 3))

theorem shape {q : ℕ × ℕ} {n : ℕ} (h : q ∈ layer n) :
    0 < q.1 ∧ q.1 ≤ 2*q.2 ∧ q.2 ≤ q.1 := by
  induction n generalizing q with
  | zero =>
    simp only [layer,mem_singleton] at h
    subst q; decide
  | succ n ih =>
    rw [layer, mem_union] at h
    rcases h with h|h <;> obtain ⟨p,hp,rfl⟩ := mem_image.mp h <;>
      obtain ⟨a,b,c⟩ := ih hp <;> dsimp [next] <;> omega

private theorem next_inj {k : ℕ} (hk : 0<k) : Function.Injective (next k) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  obtain ⟨hh,hb⟩ := Prod.mk.inj he
  dsimp [next] at hh hb
  have := Nat.eq_of_mul_eq_mul_left hk hh
  congr 1; omega

theorem branch_disjoint (n : ℕ) :
    Disjoint ((layer n).image (next 2)) ((layer n).image (next 3)) := by
  rw [Finset.disjoint_left]
  intro q h₂ h₃
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h₂
  obtain ⟨r,hr,he⟩ := mem_image.mp h₃
  obtain ⟨hs,ht⟩ := Prod.mk.inj he
  obtain ⟨a,b,c⟩ := shape hp
  obtain ⟨d,e,f⟩ := shape hr
  omega

theorem closed {K : ℕ → Prop} (h2 : ∀ x, K x → K (2*x+1))
    (h3 : ∀ x, K x → K (3*x+1)) {q : ℕ × ℕ} {n : ℕ} (h : q ∈ layer n) :
    ∀ x, K x → K (q.1*x+q.2) := by
  induction n generalizing q with
  | zero =>
    obtain rfl : q=(2,1) := by simpa [layer] using h
    exact h2
  | succ n ih =>
    rw [layer, mem_union] at h
    rcases h with h|h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      intro x hx
      convert ih hp (2*x+1) (h2 x hx) using 1; dsimp [next]; ring
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      intro x hx
      convert ih hp (3*x+1) (h3 x hx) using 1; dsimp [next]; ring

theorem slopes {q : ℕ × ℕ} {n : ℕ} (h : q ∈ layer n) :
    ∃ j≤n, q.1=2^(j+1)*3^(n-j) := by
  induction n generalizing q with
  | zero =>
    obtain rfl : q=(2,1) := by simpa [layer] using h
    exact ⟨0,by decide,rfl⟩
  | succ n ih =>
    rw [layer, mem_union] at h
    rcases h with h|h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨j,hj,hs⟩ := ih hp
      refine ⟨j+1,by omega,?_⟩
      change 2*p.1 = _
      rw [hs, Nat.succ_sub_succ, pow_succ (2:ℕ) (j+1)]
      ring
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨j,hj,hs⟩ := ih hp
      refine ⟨j,by omega,?_⟩
      change 3*p.1 = _
      rw [hs, show n+1-j=n-j+1 by omega, pow_succ (3:ℕ)]
      ring

theorem slope_count (n : ℕ) : ((layer n).image Prod.fst).card ≤ n+1 := by
  let g := fun j : ℕ => 2^(j+1)*3^(n-j)
  have h : ((layer n).image Prod.fst) ⊆ (Finset.range (n+1)).image g := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,he⟩ := slopes hp
    exact mem_image.mpr ⟨j,mem_range.mpr (by omega),he.symm⟩
  exact (card_le_card h).trans (Finset.card_image_le.trans_eq (card_range _))

theorem fiber_bound {K : ℕ → Prop} [DecidablePred K] (h1 : K 1)
    (h2 : ∀ x, K x → K (2*x+1)) (h3 : ∀ x, K x → K (3*x+1)) (n a : ℕ) :
    ((layer n).filter (fun q => q.1=a)).card ≤ Nat.count K (2*a+1) := by
  rw [Nat.count_eq_card_filter_range]
  apply Finset.card_le_card_of_injOn (fun q => q.1+q.2)
  · intro q hq
    obtain ⟨hq,ha⟩ := mem_filter.mp hq
    have h := shape hq
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega), by simpa using closed h2 h3 hq 1 h1⟩
  · rintro ⟨b,c⟩ hbc ⟨d,e⟩ hde he
    have hb := (mem_filter.mp hbc).2
    have hd := (mem_filter.mp hde).2
    dsimp at hb hd he
    exact Prod.ext (by omega) (by omega)

theorem weight_total (s : ℝ) (n : ℕ) :
    (∑ q ∈ layer n, (q.1:ℝ)^(-s)) =
      (2:ℝ)^(-s) * ((2:ℝ)^(-s)+(3:ℝ)^(-s))^n := by
  induction n with
  | zero => simp [layer]
  | succ n ih =>
    rw [layer, Finset.sum_union (branch_disjoint n),
      Finset.sum_image (next_inj (by decide : 0<2)).injOn,
      Finset.sum_image (next_inj (by decide : 0<3)).injOn]
    simp only [next, Nat.cast_mul, Nat.cast_ofNat]
    simp_rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity : (0:ℝ)≤(_ : ℕ)),
      Real.mul_rpow (by norm_num : (0:ℝ)≤3) (by positivity : (0:ℝ)≤(_ : ℕ))]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ih, pow_succ]
    ring

end KlarnerGrowth

namespace KlarnerGrowth
open Filter Finset
open scoped Topology BigOperators

theorem no_count_bound {K : ℕ → Prop} [DecidablePred K]
    (h1 : K 1) (h2 : ∀ x, K x → K (2*x+1)) (h3 : ∀ x, K x → K (3*x+1))
    (s : ℝ) (hs : 1 < (2:ℝ)^(-s)+(3:ℝ)^(-s)) :
    ¬∃ C : ℝ, ∀ x : ℕ, (Nat.count K (x+1):ℝ) ≤ C * (x:ℝ)^s := by
  rintro ⟨C,hC⟩
  let σ := (2:ℝ)^(-s)+(3:ℝ)^(-s)
  have hpos : 0 < σ := zero_lt_one.trans hs
  have hc : 0 ≤ C := by
    have h := hC 1
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
    exact (Nat.cast_nonneg _).trans h
  have bound (n : ℕ) : (2:ℝ)^(-s)*σ^n ≤ (n+1)*(C*2^s) := by
    have maps : ∀ q ∈ layer n, q.1 ∈ (layer n).image Prod.fst := fun q h => mem_image_of_mem _ h
    change (2:ℝ)^(-s)*((2:ℝ)^(-s)+(3:ℝ)^(-s))^n ≤ _
    rw [← weight_total]
    rw [← sum_fiberwise_of_maps_to' maps (fun a : ℕ => (a:ℝ)^(-s))]
    calc
      _ ≤ ∑ a ∈ (layer n).image Prod.fst, C * 2^s := by
        apply sum_le_sum
        intro a ha
        obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
        have aq : (0:ℝ)<q.1 := by exact_mod_cast (shape hq).1
        rw [sum_const, nsmul_eq_mul]
        have cards := fiber_bound h1 h2 h3 n q.1
        have cr : ((((layer n).filter (fun p => p.1=q.1)).card):ℝ) ≤
            (Nat.count K (2*q.1+1):ℝ) := by exact_mod_cast cards
        calc
          _ ≤ (C * ((2*q.1:ℕ):ℝ)^s) * (q.1:ℝ)^(-s) :=
            mul_le_mul_of_nonneg_right (cr.trans (hC (2*q.1))) (Real.rpow_nonneg (le_of_lt aq) _)
          _ = _ := by
            rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) aq.le,
              Real.rpow_neg aq.le]
            have hn := (Real.rpow_pos_of_pos aq s).ne'
            field_simp
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hc (by positivity))
        exact_mod_cast slope_count n
  have l1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (r:=σ) hs
  have l0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (r:=σ) hs
  have lim : Tendsto (fun n:ℕ => (((n:ℝ)+1)/σ^n)*(C*2^s)) atTop (𝓝 0) := by
    simpa only [pow_one, pow_zero, zero_add, add_div, zero_mul] using (l1.add l0).mul_const (C*2^s)
  have zero := ge_of_tendsto' lim (b:=(2:ℝ)^(-s)) (fun n => by
    calc (2:ℝ)^(-s) ≤ (((n:ℝ)+1)*(C*2^s))/σ^n :=
            (le_div_iff₀ (pow_pos hpos _)).mpr (bound n)
         _ = _ := by ring)
  exact (not_le_of_gt (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _)) zero

private theorem weight_margin : 1 < (2:ℝ)^(-(63/80:ℝ)) + (3:ℝ)^(-(63/80:ℝ)) := by
  have lower (a : ℝ) (ha : 0<a) (z : ℚ) (hz : (z:ℝ)^80 < (a^63)⁻¹) :
      (z:ℝ) < a^(-(63/80:ℝ)) := by
    apply lt_of_pow_lt_pow_left₀ 80 (Real.rpow_nonneg ha.le _)
    rw [← Real.rpow_mul_natCast ha.le, show -(63/80:ℝ)*(80:ℕ)= -(63:ℝ) by norm_num,
      Real.rpow_neg ha.le]
    simpa using hz
  have a := lower 2 (by norm_num) (5793/10000) (by norm_num)
  have b := lower 3 (by norm_num) (4209/10000) (by norm_num)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at a b
  linarith

theorem growth {K : ℕ → Prop} [DecidablePred K] (h1 : K 1)
    (h2 : ∀ x, K x → K (2*x+1)) (h3 : ∀ x, K x → K (3*x+1)) :
    ¬∃ C : ℝ, ∀ x : ℕ, (Nat.count K (x+1):ℝ) ≤ C * (x:ℝ)^(63/80:ℝ) :=
  no_count_bound h1 h2 h3 _ weight_margin

end KlarnerGrowth

namespace KlarnerSuffix
open KlarnerOrbit Finset
open scoped Classical

/-- Slopes of depth d affine suffixes admitting an input residue with output 1 mod 8. -/
def good (a b:ℕ) := (List.range 8).any (fun r => (a*r+b)%8==1)
def leaves : ℕ→ℕ→ℕ→List ℕ
  | 0,a,b => if good a b then [a] else []
  | d+1,a,b => leaves d (2*a) (a+b) ++ leaves d (3*a) (a+b)
def slopes := leaves 10 1 0

private noncomputable def nodes (X a b:ℕ) :=
  (range (X/a+1)).filter (fun n => Reach n ∧ (a*n+b)%8=1)

private theorem next (X a b:ℕ) (ha:0<a) :
    (nodes X a b).card ≤ 1+(nodes X (2*a) (a+b)).card+(nodes X (3*a) (a+b)).card := by
  classical
  let S := nodes X (2*a) (a+b)
  let T := nodes X (3*a) (a+b)
  let F := S.image fun v=>2*v+1
  let G := T.image fun v=>3*v+1
  have sub : nodes X a b ⊆ insert 1 (F∪G) := by
    intro n hn
    obtain ⟨hB,hN,hR⟩ := mem_filter.mp hn
    have hnX : n*a≤X := (Nat.le_div_iff_mul_le ha).mp (Nat.le_of_lt_succ (mem_range.mp hB))
    have child (u k:ℕ) (hu:Reach u) (hk:0<k) (eq:n=k*u+1) : u∈nodes X (k*a) (a+b) := by
      apply mem_filter.mpr
      constructor
      · apply mem_range.mpr
        apply Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.mul_pos hk ha)).mpr ?_)
        calc u*(k*a) ≤ n*a := by rw [eq];nlinarith
             _ ≤ X := hnX
      · exact ⟨hu,by rwa [show k*a*u+(a+b)=a*n+b by rw [eq];ring]⟩
    rcases predecessor hN with h|⟨u,hu,e⟩|⟨u,hu,e⟩
    · simp [h]
    · exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨u,child u 2 hu (by decide) e,e.symm⟩))
    · exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨u,child u 3 hu (by decide) e,e.symm⟩))
  have c:=card_le_card sub
  have i:=card_insert_le 1 (F∪G)
  have v:=card_union_le F G
  have f:F.card≤S.card:=card_image_le
  have g:G.card≤T.card:=card_image_le
  change _≤1+S.card+T.card
  omega

private theorem cover (d X a b:ℕ) (ha:0<a) :
    (nodes X a b).card ≤ 2^d-1 + ((leaves d a b).map (fun k => K (X/k))).sum := by
  induction d generalizing a b with
  | zero =>
    by_cases h:good a b=true
    · simp [leaves,h,K,Nat.count_eq_card_filter_range]
      apply Finset.card_le_card
      intro n hn
      have e:=mem_filter.mp hn
      exact mem_filter.mpr ⟨e.1,e.2.1⟩
    · have E : nodes X a b=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro n hn
        apply h
        have r:=(mem_filter.mp hn).2.2
        apply List.any_eq_true.mpr
        refine ⟨n%8,List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
        simp only [beq_iff_eq]
        exact (show (a*(n%8)+b)%8=(a*n+b)%8 from ((Nat.mod_modEq n 8).mul_left a).add_right b).trans r
      simp [leaves,h,E]
  | succ d ih =>
    have S := next X a b ha
    have L := ih (2*a) (a+b) (by omega)
    have R := ih (3*a) (a+b) (by omega)
    simp only [leaves,List.map_append,List.sum_append,pow_succ]
    have : 0<2^d := by positivity
    omega

theorem suffix_bound (X:ℕ) :
    K1 X ≤ 1023 + (slopes.map (fun a=>K (X/a))).sum := by
  simpa [slopes,K1,nodes,Nat.count_eq_card_filter_range] using cover 10 X 1 0 (by decide)

theorem pos : ∀ a∈slopes, 0<a := by decide
end KlarnerSuffix

namespace KlarnerSuffix

/-- Integer upper endpoints for the 80th-root certificates, denominator 10^8. -/
private def cost : ℕ → ℕ
  | 6 => 24389669
  | 1594323 => 1305
  | 1062882 => 1796
  | 708588 => 2471
  | 472392 => 3401
  | 314928 => 4680
  | 209952 => 6440
  | 139968 => 8862
  | 93312 => 12195
  | 62208 => 16783
  | _ => 0

private theorem root_bound (d q:ℕ) (hd:0<d)
    (h:(10^8:ℕ)^80≤q^80*d^63) :
    (d:ℝ)^(-(63/80:ℝ)) ≤ (q:ℝ)/(10^8) := by
  have pd : (0:ℝ)<d := by exact_mod_cast hd
  have e : ((d:ℝ)^(63/80:ℝ))^80=(d:ℝ)^(63:ℕ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul pd.le]
    norm_num
  rw [Real.rpow_neg pd.le,inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos pd _)]
  apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 80≠0)).mp
  rw [one_pow,mul_pow,div_pow,e]
  have H : ((10^8:ℝ)^80)≤(q:ℝ)^80*(d:ℝ)^63 := by exact_mod_cast h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
  exact H

private def costs := 6 :: slopes.map (fun a=>27*a)

private theorem certified : ∀ d∈costs, 0<d ∧ (10^8:ℕ)^80≤(cost d)^80*d^63 := by decide

private theorem sum_cost (l:List ℕ) :
    ((l.map (fun d=>(cost d:ℝ)/(10^8))).sum)=((l.map cost).sum:ℝ)/(10^8) := by
  induction l with
  | nil => simp
  | cons h l ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div,ih]

theorem contraction : (801/200:ℝ)*((6:ℝ)^(-(63/80:ℝ)) +
    (slopes.map (fun a => ((27*a:ℕ):ℝ)^(-(63/80:ℝ)))).sum)<1 := by
  have B := List.sum_le_sum (l:=costs) (fun d hd => root_bound d (cost d) (certified d hd).1 (certified d hd).2)
  rw [sum_cost] at B
  have C : (costs.map cost).sum = 24966223 := by decide
  rw [C] at B
  simp only [costs,List.map_cons,List.sum_cons,List.map_map] at B
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left B (by norm_num : 0≤(801/200:ℝ)))
  norm_num
end KlarnerSuffix

namespace KlarnerOrbit
open Finset Filter
open scoped Topology

theorem counting_of_eventual {d : ℝ} (dpos : 0≤d)
    (h : ∀ᶠ n : ℕ in atTop, (OMA.S_oeis_a073942.a n : ℝ) ≤ d * n) :
    ∃ C : ℝ, ∀ X : ℕ, (K X : ℝ) ≤ d*(U X : ℝ)+C := by
  open OMA.S_oeis_a073942 in
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  open OMA.S_oeis_a073942 in
  refine ⟨(a (N+1) : ℝ)+d, fun X => ?_⟩
  open OMA.S_oeis_a073942 in
  have hh : (K X:ℝ) ≤ a (U X+1) := by exact_mod_cast (Nat.le_succ _).trans (rank_before_next_gap X)
  by_cases hbig : N≤U X+1
  · have est := hN _ hbig
    push_cast at est
    have : (0:ℝ)≤OMA.S_oeis_a073942.a (N+1) := by positivity
    linarith
  · have small : OMA.S_oeis_a073942.a (U X+1) ≤ OMA.S_oeis_a073942.a (N+1) := by
      apply Nat.nth_monotone infinite_gaps
      omega
    have small' : (OMA.S_oeis_a073942.a (U X+1):ℝ) ≤ OMA.S_oeis_a073942.a (N+1) := by exact_mod_cast small
    have := mul_nonneg dpos (Nat.cast_nonneg (α:=ℝ) (U X))
    linarith

/-- A finite dilation inequality with a strictly contracting weighted sum implies a
power bound. Distinct labels may use the same denominator. -/
theorem power_bound_of_contraction {ι : Type*} (I : Finset ι) (D : ι → ℕ)
    (F : ℕ → ℝ) (F0 : F 0 ≤ 0) (s d C₀ : ℝ) (hs : 0 ≤ s) (hd : 0≤d)
    (hD : ∀ i∈I, 1<D i)
    (contract : d * (∑ i∈I, ((D i : ℝ)^s)⁻¹) < 1)
    (step : ∀ X : ℕ, F X ≤ C₀+d*(∑ i∈I, F (X/D i))) :
    ∃ C : ℝ, ∀ X : ℕ, F X ≤ C*(X:ℝ)^s := by
  let w := d * (∑ i∈I, ((D i : ℝ)^s)⁻¹)
  have gap : 0<1-w := sub_pos.mpr contract
  let C := max C₀ 0 / (1-w)
  have cpos : 0≤C := div_nonneg (le_max_right _ _) gap.le
  have slack : C₀≤C*(1-w) := by
    dsimp [C]; rw [div_mul_cancel₀ _ gap.ne']; exact le_max_left _ _
  refine ⟨C,?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
    by_cases hx : X=0
    · subst X; exact F0.trans (mul_nonneg cpos (Real.rpow_nonneg (by positivity) _))
    have x1 : 1≤(X:ℝ)^s := Real.one_le_rpow (by exact_mod_cast (show 1≤X by omega)) hs
    have each (i) (hi : i∈I) : F (X/D i) ≤ C*(X:ℝ)^s * ((D i:ℝ)^s)⁻¹ := by
      have pos : 0<D i := by have := hD i hi; omega
      have nd : ((X / D i : ℕ):ℝ) ≤ (X:ℝ)/(D i:ℝ) := by
        apply (le_div_iff₀ (by exact_mod_cast pos : (0:ℝ)<D i)).mpr
        exact_mod_cast Nat.div_mul_le_self X (D i)
      calc F (X/D i) ≤ C * (↑(X/D i) : ℝ)^s :=
            ih _ (Nat.div_lt_self (by omega) (hD i hi))
        _ ≤ C*((X:ℝ)/(D i:ℝ))^s := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) nd hs) cpos
        _ = _ := by rw [Real.div_rpow (by positivity) (by positivity)]; ring
    have isum := sum_le_sum each
    rw [← Finset.mul_sum] at isum
    calc F X ≤ C₀+d*(∑ i∈I, F (X/D i)) := step X
      _ ≤ C₀+d*((C*(X:ℝ)^s)*(∑ i∈I, ((D i : ℝ)^s)⁻¹)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left isum hd) _
      _ = C₀+(C*(X:ℝ)^s)*w := by dsimp [w]; ring
      _ ≤ C*(1-w)*(X:ℝ)^s+(C*(X:ℝ)^s)*w := by
        apply add_le_add_left
        exact slack.trans (le_mul_of_one_le_right (mul_nonneg cpos gap.le) x1)
      _ = C*(X:ℝ)^s := by ring

theorem power_bound_list (ds : List ℕ) (F : ℕ → ℝ) (F0 : F 0 ≤ 0)
    (s d C₀ : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ d) (hD : ∀ m∈ds, 1 < m)
    (contract : d * (ds.map (fun m : ℕ => ((m : ℝ)^s)⁻¹)).sum < 1)
    (step : ∀ X : ℕ, F X ≤ C₀+d*(ds.map (fun m => F (X/m))).sum) :
    ∃ C : ℝ, ∀ X : ℕ, F X ≤ C*(X:ℝ)^s := by
  have cast (f : ℕ → ℝ) : (∑ i : Fin ds.length, f (ds.get i)) = (ds.map f).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (f ∘ ds.get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  apply power_bound_of_contraction Finset.univ ds.get F F0 s d C₀ hs hd
  · exact fun i _ => hD _ (ds.get_mem i)
  · simpa only [cast (fun m => ((m : ℝ)^s)⁻¹)] using contract
  · intro X
    simpa only [cast (fun m => F (X/m))] using step X

end KlarnerOrbit

namespace KlarnerOrbit
open Filter Asymptotics Topology
noncomputable section
open scoped Classical

abbrev expo : ℝ := 63/80
abbrev cut : ℝ := 801/200

def denoms (L : List ℕ) := 6 :: L.map (27*·)

theorem large_denoms (L : List ℕ) (h : ∀ a∈L,0<a) :
    ∀ a∈denoms L, 1<a := by
  intro a ha
  simp [denoms] at ha
  rcases ha with rfl | ⟨m,hm,rfl⟩
  · decide
  · have := h m hm; omega

theorem cost_denoms (L : List ℕ)
    (h : cut * ((6:ℝ)^(-expo) + (L.map (fun a => ((27*a:ℕ):ℝ)^(-expo))).sum)<1) :
    cut * ((denoms L).map (fun m : ℕ => ((m:ℝ)^expo)⁻¹)).sum < 1 := by
  simp only [denoms,List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
  have A : ∀ n : ℕ, (n:ℝ)^(-expo) = ((n:ℝ)^expo)⁻¹ :=
    fun n => Real.rpow_neg (Nat.cast_nonneg n) _
  simpa only [Nat.cast_ofNat,A,Real.rpow_neg (by norm_num : (0:ℝ)≤6)] using h

private theorem scaled_count (L : List ℕ) (X : ℕ) :
    (((L.map (fun a => K (X/27/a))).sum : ℕ) : ℝ) =
    (L.map (fun a => (K (X/(27*a)):ℝ))).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    rw [ih,Nat.div_div_eq_div_mul]

theorem count_recurrence (L : List ℕ)
    (cover : ∀ X, K1 X ≤ 1023+(L.map (fun a=>K (X/a))).sum)
    (C : ℝ) (rank : ∀ X, (K X:ℝ) ≤ cut*(U X:ℝ)+C) :
    ∀ X, (K X:ℝ) ≤ (C+cut*1024) + cut*((denoms L).map (fun a=>(K (X/a):ℝ))).sum := by
  intro X
  have estimate : U X ≤ 1024 + K (X/6) + (L.map (fun a=>K (X/27/a))).sum := by
    have h1 := pair_count_cover X
    have h2 := cover (X/27)
    omega
  have auxiliary : (U X:ℝ) ≤ 1024 + (K (X/6):ℝ) + (((L.map (fun a=>K (X/27/a))).sum:ℕ):ℝ) := by
    exact_mod_cast estimate
  rw [scaled_count] at auxiliary
  have rankX := rank X
  simp only [denoms,List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
  dsimp only [cut] at rankX ⊢
  linarith

theorem zero_count : (K 0:ℝ) ≤ 0 := by
  have h : ¬ Reach 0 := by intro v; have := reach_mod v; omega
  simp [K,Nat.count_succ,h]

end
end KlarnerOrbit

namespace KlarnerOrbit
open Filter
open scoped Topology Classical

private theorem no_uniform_rank (h : ∃ C:ℝ, ∀ X, (K X:ℝ) ≤ cut*(U X:ℝ)+C) : False := by
  classical
  obtain ⟨C,rank⟩ := h
  have powBound := power_bound_list (denoms KlarnerSuffix.slopes) (fun X => (K X:ℝ)) zero_count
    expo cut (C+cut*1024) (by norm_num [expo]) (by norm_num [cut])
    (large_denoms _ KlarnerSuffix.pos) (cost_denoms _ KlarnerSuffix.contraction)
    (count_recurrence _ KlarnerSuffix.suffix_bound C rank)
  exact KlarnerGrowth.growth (K:=Reach) Reach.one (fun _ => Reach.left) (fun _ => Reach.right) powBound

/-- Infinitely often the jth gap has rank greater than 4.005 times j. -/
theorem often_large : ∃ᶠ j:ℕ in atTop, (801/200:ℝ)*j < OMA.S_oeis_a073942.a j := by
  by_contra! h
  exact no_uniform_rank (counting_of_eventual (d:=cut) (by norm_num [cut]) h)

theorem false_interval : ¬ (type_of% @OMA.S_oeis_a073942.main) := by
  rintro ⟨c,_,hc,hlim⟩
  apply no_uniform_rank
  apply counting_of_limit hlim _ (by norm_num [cut])
  dsimp [cut]
  linarith

end KlarnerOrbit

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a073942.main) :=
  KlarnerOrbit.false_interval
