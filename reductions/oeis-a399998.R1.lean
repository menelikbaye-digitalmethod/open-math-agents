import OMAStatements.S_oeis_a399998

/-!
# First passages in Rok Cestnik's nested recurrence (OEIS A399998)

The recurrence with natural subtraction has a unique total solution a,
and every level v has a strictly increasing first hitting time T(v).
A negative index in the original integer recurrence could first occur
only at an index of the form T(T(v)). A checked prefix handles v ≤ 32.

For the asymptotic, an eventual upper envelope C sqrt(n) on a(n) forces
every lower envelope D sqrt(n) with C³D < 2, and conversely a lower bound
forces all upper envelopes with C³D > 2. The proof counts increments of
the square root along the strictly decreasing chain of references.
Thus an upper envelope at the predicted constant forces convergence.
To test this envelope, it suffices to consider the first hits of the
perfect squares. The second remaining question asks for a one-sided
integer bound just at these hits. It is necessary as well as sufficient.

Source: Rok Cestnik, OEIS A399998, https://oeis.org/A399998.
Credit: @masmt555. Agent: codex. Model: gpt-6.2-astra.
-/

namespace OMA.R_oeis_a399998_R1

/-- No unsafe index among successive first passages beyond the certified
prefix. The hypothesis on T says that T(v) is the first hit of level v. -/
def H1 : Prop := ∀ a T : ℕ → ℕ, a 0=0 →
  (∀ n, a (n+1)=a (n-a (a n)^2)+1) →
  (∀ v, a (T v)=v) → (∀ v n, v ≤ a n → T v ≤ n) →
  ∀ v ≥ 33, v^2 ≤ T (T v)

/-- The first hit of level k² is eventually at least
(1/√2 − ε)k⁴ for each ε>0, expressed in integers only. -/
def H2 : Prop := ∀ a T : ℕ → ℕ, a 0=0 →
  (∀ n, a (n+1)=a (n-a (a n)^2)+1) →
  (∀ v, a (T v)=v) → (∀ v n, v ≤ a n → T v ≤ n) →
  ∀ h : ℕ, ∃ K : ℕ, ∀ k≥K, h*k^8 ≤ (2*h+1)*(T (k^2))^2

namespace NestedSquare

/-- The recurrence with natural subtraction always gives a backward lookup. -/
theorem prefix_index_bound {a : ℕ → ℕ} (N : ℕ) (zero : a 0=0)
    (step : ∀ n<N, a (n+1)=a (n-a (a n)^2)+1) : ∀ i ≤ N, a i ≤ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => omega
    | succ n =>
      rw [step n (by omega)]
      have b := Nat.sub_le n (a (a n)^2)
      have := ih (n-a (a n)^2) (by omega) (by omega)
      omega

/-- Finite computation certificates determine the genuine recurrence up to
and including their last checked entry. No untruncated safety is assumed. -/
theorem prefix_agrees {a b : ℕ → ℕ} (N : ℕ) (az : a 0=0) (bz : b 0=0)
    (ast : ∀ n<N, a (n+1)=a (n-a (a n)^2)+1)
    (bst : ∀ n<N, b (n+1)=b (n-b (b n)^2)+1) : ∀ i ≤ N, a i=b i := by
  have bd := prefix_index_bound N az ast
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => exact az.trans bz.symm
    | succ n =>
      have an := bd n (by omega)
      have eq := ih n (by omega) (by omega)
      have inner : a (a n)=b (b n) := (ih (a n) (by omega) (by omega)).trans (congrArg b eq)
      have back := Nat.sub_le n (b (b n)^2)
      rw [ast n (by omega),bst n (by omega),inner,ih (n-b (b n)^2) (by omega) (by omega)]

/-- The natural (truncated) recurrence has exactly one total solution. -/
theorem canonical_unique : ∃! a : ℕ → ℕ,
    a 0=0 ∧ ∀ n, a (n+1)=a (n-a (a n)^2)+1 := by
  let F : (n : ℕ) → ((j : ℕ) → j<n → Fin (j+1)) → Fin (n+1)
    | 0, _ => 0
    | n+1, past =>
      let s := past n (by omega)
      let e := past s.val (by have := s.isLt; omega)
      let z := n-e.val^2
      let r := past z (by dsimp [z]; omega)
      ⟨r.val+1,by have := r.isLt; dsimp [z] at this; omega⟩
  let A (n : ℕ) : Fin (n+1) := Nat.strongRec F n
  let a (n : ℕ) : ℕ := (A n).val
  have unfoldA (n : ℕ) : A n = F n (fun j _ => A j) := Nat.strongRec_eq F n
  have az : a 0=0 := by dsimp only [a]; rw [unfoldA 0]; rfl
  have ast (n : ℕ) : a (n+1)=a (n-a (a n)^2)+1 := by
    change (A (n+1)).val = _
    rw [unfoldA (n+1)]
  refine ⟨a,⟨az,ast⟩,?_⟩
  rintro b ⟨bz,bst⟩
  funext i
  exact prefix_agrees i bz az (fun n _ => bst n) (fun n _ => ast n) i le_rfl

/-- All positive terms are positive. A noninitial step therefore always uses a
source at most n−1, even when natural subtraction truncates the source to zero. -/
theorem half_bound {a : ℕ → ℕ} (az:a 0=0)
    (step : ∀ n, a (n+1)=a (n-a (a n)^2)+1) (i : ℕ) : 2*a i  ≤  i+1 := by
  have pos (j : ℕ) (hj : 0<j) : 0<a j := by
    cases j with
    | zero => omega
    | succ j => rw [step]; omega
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => omega
    | succ n =>
      by_cases nz : n=0
      · subst n; rw [step]; simp [az]
      have q := pos (a n) (pos n (by omega))
      have q2 : 0<a (a n)^2 := pow_pos q _
      have bound := ih (n-a (a n)^2) (by omega)
      rw [step]
      omega

end NestedSquare

namespace NestedSquare

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
/-- A kernel-certified checkpoint for the original, untruncated index condition. -/
theorem safe_prefix_1024 {a : ℕ → ℕ} (az : a 0=0)
    (step : ∀ n, a (n+1)=a (n-a (a n)^2)+1) :
    a 1024=36 ∧ a (a 1024)=6 ∧ ∀ n ≤ 1024, a (a n)^2 ≤ n := by
  -- The i-th byte is the proposed value at i. The proof rechecks all entries.
  let packed : ℕ := 0x282427262624282a262a28282828282627272a27252726272627282a2625262327292729272727272725272624262a262526282627292524272625252629242627252326262623262926242527262922252626292624222523252624222525252222282228262626262324252628252224202524252928252325262125212725252520272524252822242525242422282425262421232324272225212325222524212427232324272124222428212124242320202724222526222322232720272120241f24232022272122251e202321262424202326222323262223242624222024232326211f231e202321232122232126221f1f25232222251f221e22261f222025231e1f221f21222022211d222420231e23221f25211e1f251f21202423211f222521212024201d1f211e20201f221e2521242020222121201e201d20241e211f241d201e212120211f241f1c22231d201f22211f1d201d1f1d1e201e1f1d1f1e1f2421201e231b251e1c1d1f201e231e1e21231f1f211e20241d1f1c211f21221d1d1c241d1e201f1e1e1c1e1b1d1e1c211e1c251e1c1d221e1d1d1b1f211c1d1b201d20241d1b1b211d231f1e1e201b1c211c1d1c231b1d1a201b1d1e1d1a201a1b201c1c1e1d1b1f1d1d1c1c1a1b221b1c1e1f1b1b231c1a1f201c1b1b1d1d1f1a1b1c1b191b221a211b1f1a1e1d1a1c1b191a1b1b1a1d1c191e1c1a191a1919211a1c1c1e1a1a1c1a181d181b1a1a1c181a191b1b1a18191a1e201e1b171d19191b1918191a1a191e19171f18191a1c1b181d181b1e1918181819171b1718191817181c181a1a1817181719181d16161e171817181a171c17181d1817171719151b1617181716161b1717191516171618181a1618151615161519171816171c151817161817171516151617181717161b17141a1517171615151a171817141616151417191417141514141613171713161514141615121613141514151518131615141314151414161513141314181713151213141314131715141413121314131214141213121311161212111213121312131413131211121315111310111211121111111212111011121112131210111011101310110f111210111011121411100f111110111010101011100f1011100f0f0f0f100f0e11100f0f0e130e0f0e0f100e13100f0e100d0f0e0e0e120f0e0d0f0f0e100d0e0d0d0d0e0d0d0d0f0e0d0c0c0e0d0c0c110e0d0c0e100d0c0e0d0c0d0b0d0d0f0c100d0c0b0c0a0c0b0d0b0f0c0b0e0c0c0b0a0c0b0d0b0a0c0e0b0a0c0b0a0c090d0a0d0a0e0b0a0d0b080a090c0a0d0a090c0a0c090a0a090c09070a0a0b0a0c09070b070b08090a060b080609060a070808050a06050708090607070508050906070804080604070407050606030704050504060305040305030403030402030202010100
  let tab (n : ℕ) := (packed >>> (8*n)) % 256
  have cert : (tab 0=0 ∧ tab 1024=36 ∧ tab (tab 1024)=6) ∧
      ((List.range 1025).all (fun n => decide (tab (tab n)^2 ≤ n ∧
        tab (n+1)=tab (n-tab (tab n)^2)+1)))=true := by decide +kernel
  have point (n : ℕ) (hn : n ≤ 1024) :=
    of_decide_eq_true (List.all_eq_true.mp cert.2 n (List.mem_range.mpr (show n<1025 by omega)))
  have agree := prefix_agrees 1024 az cert.1.1 (fun n _ => step n)
    (fun n hn => (point n (by omega)).2)
  have low (n : ℕ) (hn:n ≤ 1024) : a n ≤ 1024 :=
    (prefix_index_bound 1024 az (fun i _ => step i) n hn).trans hn
  have nested (n : ℕ) (hn:n ≤ 1024) : a (a n)=tab (tab n) :=
    (agree (a n) (low n hn)).trans (congrArg tab (agree n hn))
  refine ⟨(agree _ le_rfl).trans cert.1.2.1,(nested _ le_rfl).trans cert.1.2.2,?_⟩
  intro n hn
  rw [nested n hn]
  exact (point n hn).1

end NestedSquare

namespace NestedSquare

/-- A term cannot first skip a level, even if consecutive values jump by more than one. -/
theorem visits_below {a : ℕ → ℕ} (az : a 0=0)
    (step : ∀ n, a (n+1)=a (n-a (a n)^2)+1) (n v : ℕ) (low : v ≤ a n) :
    ∃ k ≤ n, a k=v := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨0,le_rfl,by omega⟩
    | succ j =>
      by_cases top : a (j+1)=v
      · exact ⟨j+1,le_rfl,top⟩
      have eq := step j
      have back := Nat.sub_le j (a (a j)^2)
      obtain ⟨k,hk,atK⟩ := ih (j-a (a j)^2) (by omega) (by omega)
      exact ⟨k,by omega,atK⟩

/-- A bounded solution would have bounded jumps in its source, forcing the
values to exceed the proposed bound by tracing the recursion sufficiently far. -/
theorem range_unbounded {a : ℕ → ℕ} (step : ∀ n, a (n+1)=a (n-a (a n)^2)+1)
    (v : ℕ) : ∃ n, v ≤ a n := by
  by_contra! small
  have depth (n : ℕ) : n ≤ (v^2+1)*a n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => omega
      | succ j =>
        have q := Nat.pow_le_pow_left (small (a j)).le 2
        have old := ih (j-a (a j)^2) (by omega)
        rw [step j,Nat.mul_add, Nat.mul_one]
        omega
  let N := (v^2+1)*v+1
  have big := depth N
  have lim := Nat.mul_le_mul_left (v^2+1) (small N).le
  change (v^2+1)*v+1 ≤ _ at big
  omega

/-- First-passage times turn the original full safety condition into one
inequality per pair of successive first passages. The first unsafe index,
if there is one, must itself be the first passage of a first passage. -/
theorem first_passage {a : ℕ → ℕ} (az : a 0=0)
    (step : ∀ n, a (n+1)=a (n-a (a n)^2)+1) :
    ∃ T : ℕ → ℕ, StrictMono T ∧ (∀ v, a (T v)=v) ∧
      (∀ v n, v ≤ a n → T v ≤ n) ∧
      ((∀ n, a (a n)^2 ≤ n) ↔ ∀ v, v^2 ≤ T (T v)) ∧
      (∀ n, (∀ k<n, a (a k)^2 ≤ k) → n<a (a n)^2 → n=T (T (a (a n)))) := by
  classical
  have reaches (v : ℕ) : ∃ k, a k=v := by
    obtain ⟨n,large⟩ := range_unbounded step v
    obtain ⟨k,_,hit⟩ := visits_below az step n v large
    exact ⟨k,hit⟩
  let T (v : ℕ) := Nat.find (reaches v)
  have hit (v : ℕ) : a (T v)=v := Nat.find_spec (reaches v)
  have first (v n : ℕ) (low : v ≤ a n) : T v ≤ n := by
    obtain ⟨k,kn,atK⟩ := visits_below az step n v low
    exact (Nat.find_min' (reaches v) atK).trans kn
  have mono : StrictMono T := by
    apply strictMono_nat_of_lt_succ
    intro j
    have lo := first j (T (j+1)) (by rw [hit]; omega)
    apply lt_of_le_of_ne lo
    intro eq
    have clash := congrArg a eq
    rw [hit,hit] at clash
    omega
  have below (n : ℕ) : T (T (a (a n))) ≤ n :=
    (mono.monotone (first _ (a n) le_rfl)).trans (first _ n le_rfl)
  refine ⟨T,mono,hit,first,⟨?_,?_⟩,?_⟩
  · intro all v
    simpa only [hit] using all (T (T v))
  · intro records n
    exact (records (a (a n))).trans (below n)
  · intro n safe firstBad
    apply le_antisymm _ (below n)
    by_contra! earlier
    have ok := safe _ earlier
    simp only [hit] at ok
    omega

end NestedSquare

namespace NestedSquare

/-- The certificate through 1024 removes all levels below 33 from the
first-passage test: if T(T(v)) is outside the certificate and v ≤ 32, its
lower bound v² is already smaller than the endpoint of the certificate. -/
theorem safety_record_tail {a : ℕ → ℕ} (az : a 0=0)
    (step : ∀ n, a (n+1)=a (n-a (a n)^2)+1) :
    ∃ T : ℕ → ℕ, StrictMono T ∧ (∀ v, a (T v)=v) ∧
      (∀ v n, v ≤ a n → T v ≤ n) ∧
      ((∀ n, a (a n)^2 ≤ n) ↔ ∀ v ≥ 33, v^2 ≤ T (T v)) := by
  obtain ⟨T,mono,hit,first,eq,_⟩ := first_passage az step
  refine ⟨T,mono,hit,first,⟨fun safe v _ => eq.mp safe v,?_⟩⟩
  intro large
  apply eq.mpr
  intro v
  by_cases high : 33 ≤ v
  · exact large v high
  by_cases seen : T (T v) ≤ 1024
  · have certified := (safe_prefix_1024 az step).2.2 _ seen
    simpa only [hit] using certified
  · have small := Nat.pow_le_pow_left (show v ≤ 32 by omega) 2
    norm_num at small
    omega

end NestedSquare

namespace NestedSquare

/-- Outside a strict record of both the sequence and its evaluated index, all
safety estimates follow from earlier indices. -/
theorem inherited_safety {a : ℕ → ℕ} (az : a 0=0)
    (step : ∀ n, a (n+1)=a (n-a (a n)^2)+1) {n : ℕ}
    (earlier : ∀ k<n, a (a k)^2 ≤ k)
    (old : (∃ j<n, a n ≤ a j) ∨ ∃ j<a n, a (a n) ≤ a j) : a (a n)^2 ≤ n := by
  rcases old with ⟨j,jn,val⟩|⟨j,jv,val⟩
  · obtain ⟨k,kj,eq⟩ := visits_below az step j (a n) val
    have ok := earlier k (kj.trans_lt jn)
    rw [eq] at ok
    omega
  · obtain ⟨k,kn,eq⟩ := visits_below az step n j jv.le
    have kk : k<n := lt_of_le_of_ne kn (fun e => by subst k; omega)
    have ok := earlier k kk
    rw [eq] at ok
    exact ((Nat.pow_le_pow_left val 2).trans ok).trans kn

/-- At a new noninitial level, the squared delay really is lost time between
the two first arrivals, even without supposing global index safety. -/
theorem first_passage_gap {a T : ℕ → ℕ} (az : a 0=0)
    (step : ∀ n, a (n+1)=a (n-a (a n)^2)+1) (hit : ∀ v, a (T v)=v)
    (first : ∀ v n, v ≤ a n → T v ≤ n) {v : ℕ} (hv : 0<v) :
    T v+1+a (a (T (v+1)-1))^2 ≤ T (v+1) ∧ T v+2 ≤ T (v+1) := by
  have Tvpos : T v ≠ 0 := by
    intro bad
    have e := hit v
    rw [bad,az] at e
    omega
  have Tpos : T (v+1) ≠ 0 := by
    intro bad
    have e := hit (v+1)
    rw [bad,az] at e
    omega
  let t := T (v+1)-1
  have succ : t+1=T (v+1) := by dsimp [t]; omega
  have at_t := step t
  rw [succ,hit] at at_t
  have back : v = a (t-a (a t)^2) := by omega
  have ix := first v (t-a (a t)^2) back.le
  have tpos : 0<t := by have := Nat.sub_le t (a (a t)^2); omega
  have pos (j:ℕ) (hj:0<j) : 0<a j := by
    cases j with
    | zero => omega
    | succ j => rw [step]; omega
  have sqpos := pow_pos (pos (a t) (pos t tpos)) 2
  change T v+1+a (a t)^2 ≤ T (v+1) ∧ _
  omega

end NestedSquare

open Filter Finset
open scoped Topology
namespace NestedEnvelope

theorem potential_upper {a p : ℕ → ℕ} {f : ℕ → ℝ} {c : ℝ}
    (hp : ∀ n, p n ≤ n) (ha : ∀ n, a (n+1)=a (p n)+1)
    (h : ∀ᶠ n in atTop, f (n+1)-f (p n) ≤ c) :
    ∃ B : ℝ, ∀ n, f n ≤ B+c*(a n:ℝ) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  let B := ∑ j ∈ range (k+1), |f j - c*a j|
  refine ⟨B,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hk' : n ≤ k
    · have he := Finset.single_le_sum (s:=range (k+1)) (f:=fun j => |f j-c*a j|)
          (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega : n<k+1))
      have hr : f n-c*a n ≤ B := (le_abs_self _).trans he
      linarith
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have hr := ih (p j) (by have := hp j; omega)
    have he := hk j (by omega)
    rw [ha,Nat.cast_succ]
    linarith

theorem sqrtNat : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem small_jumps {J : ℕ→ℕ} {B d : ℝ} (B0 : 0≤B) (hd : B/2<d)
    (hJ : ∀ᶠ n : ℕ in atTop, (J n:ℝ) ≤ B*Real.sqrt n) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt (n+1:ℕ)-Real.sqrt (n-J n:ℕ) ≤ d := by
  let e := (B/2+d)/2
  have e0 : 0<e := by dsimp [e]; linarith
  have gap : 0 < 2*e-B := by dsimp [e]; linarith
  have rem : 0< d-e := by dsimp [e]; linarith
  filter_upwards [hJ,sqrtNat.eventually_ge_atTop B,sqrtNat.eventually_ge_atTop e,
    (sqrtNat.const_mul_atTop gap).eventually_ge_atTop (e^2),
    (sqrtNat.const_mul_atTop rem).eventually_ge_atTop 1] with n hj hn he hge hde
  set Y := Real.sqrt (n:ℝ) with ydef
  change (J n:ℝ) ≤ B*Y at hj
  change e^2≤(2*e-B)*Y at hge
  change 1≤(d-e)*Y at hde
  have Y0 : 0≤Y := Real.sqrt_nonneg _
  have sq : Y^2=n := Real.sq_sqrt (Nat.cast_nonneg _)
  have valid : J n ≤ n := by
    have q := mul_le_mul_of_nonneg_right hn Y0
    exact_mod_cast (by nlinarith only [q,sq,hj] : (J n:ℝ) ≤ n)
  have hsub : Y-e ≤ Real.sqrt (n-J n:ℕ) := by
    rw [Real.le_sqrt (by linarith) (Nat.cast_nonneg _),Nat.cast_sub valid]
    nlinarith only [hge,sq,hj]
  have htop : Real.sqrt (n+1:ℕ) ≤ Y+(d-e) := by
    rw [Real.sqrt_le_left (by linarith)]
    push_cast
    nlinarith only [hde,sq,sq_nonneg (d-e)]
  linarith

theorem big_jumps {J : ℕ→ℕ} {B d : ℝ} (hd : 2*d<B)
    (hJ : ∀ᶠ n : ℕ in atTop, B*Real.sqrt n ≤ (J n:ℝ))
    (hv : ∀ᶠ n : ℕ in atTop, J n ≤ n) :
    ∀ᶠ n : ℕ in atTop, d ≤ Real.sqrt (n+1:ℕ)-Real.sqrt (n-J n:ℕ) := by
  filter_upwards [hJ,hv,sqrtNat.eventually_ge_atTop d] with n hj hn hge
  set Y := Real.sqrt (n:ℝ) with ydef
  have Y0 : 0≤Y := Real.sqrt_nonneg _
  have sq : Y^2=n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hsub : Real.sqrt (n-J n:ℕ) ≤ Y-d := by
    rw [Real.sqrt_le_left (by linarith),Nat.cast_sub hn]
    change B*Y ≤ (J n:ℝ) at hj
    nlinarith only [sq,hj,mul_nonneg (sub_nonneg.mpr hd.le) Y0,sq_nonneg d]
  have htop : Y ≤ Real.sqrt (n+1:ℕ) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
  linarith

theorem upper_forces_lower {a : ℕ→ℕ} (rule : ∀ n, a (n+1)=a (n-a (a n)^2)+1)
    {C D : ℝ} (C0 : 0<C) (D0 : 0<D) (hCD : C^3*D<2)
    (up : ∀ᶠ n : ℕ in atTop, (a n:ℝ) ≤ C*Real.sqrt n) :
    ∀ᶠ n : ℕ in atTop, D*Real.sqrt n ≤ a n := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp up
  let M := ∑ j∈range K, (a j:ℝ)^2
  have hJ : ∀ᶠ n : ℕ in atTop, ((a (a n)^2:ℕ):ℝ) ≤ C^3*Real.sqrt n := by
    filter_upwards [up,(sqrtNat.const_mul_atTop (show 0<C^3 by positivity)).eventually_ge_atTop M] with n hn hM
    push_cast
    by_cases h : K≤a n
    · have q := hK (a n) h
      have q' := pow_le_pow_left₀ (Nat.cast_nonneg _) q 2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at q'
      nlinarith only [q',mul_le_mul_of_nonneg_left hn (sq_nonneg C)]
    · have q : (a (a n):ℝ)^2 ≤ M := Finset.single_le_sum (s:=range K) (f:=fun j => (a j:ℝ)^2)
          (fun j _ => sq_nonneg _) (mem_range.mpr (by omega))
      exact q.trans hM
  have hd : C^3/2 < 1/D := (lt_div_iff₀ D0).mpr (by linarith)
  obtain ⟨d,hd1,hd2⟩ := exists_between hd
  have d0 : 0<d := lt_trans (by positivity) hd1
  have cd : d*D<1 := (lt_div_iff₀ D0).mp hd2
  obtain ⟨B,hB⟩ := potential_upper (f:=fun n : ℕ => Real.sqrt n) (fun n => Nat.sub_le _ _) rule
    (small_jumps (by positivity) hd1 hJ)
  filter_upwards [(sqrtNat.const_mul_atTop (sub_pos.mpr cd)).eventually_ge_atTop B] with n hn
  change B ≤ (1-d*D)*Real.sqrt n at hn
  apply le_of_not_gt
  intro hf
  nlinarith only [hB n, hn, mul_lt_mul_of_pos_left hf d0]

theorem lower_forces_upper {a : ℕ→ℕ} (rule : ∀ n, a (n+1)=a (n-a (a n)^2)+1)
    {C D : ℝ} (C0 : 0<C) (D0 : 0<D) (hCD : 2<C^3*D)
    (lo : ∀ᶠ n : ℕ in atTop, C*Real.sqrt n ≤ a n) :
    ∀ᶠ n : ℕ in atTop, (a n:ℝ) ≤ D*Real.sqrt n := by
  have hdiv : Tendsto a atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(sqrtNat.const_mul_atTop C0).eventually_ge_atTop (b:ℝ),lo] with n hg hl
    exact_mod_cast hg.trans hl
  have hv : ∀ᶠ n : ℕ in atTop, a (a n)^2≤n := by
    have hd := ((tendsto_add_atTop_iff_nat 1).mpr hdiv).eventually_gt_atTop (a 0+1)
    filter_upwards [hd] with n hn
    by_contra! h
    have he : n-a (a n)^2=0 := Nat.sub_eq_zero_of_le h.le
    change a 0+1<a (n+1) at hn
    rw [rule,he] at hn
    omega
  have hJ : ∀ᶠ n : ℕ in atTop, C^3*Real.sqrt n ≤ ((a (a n)^2:ℕ):ℝ) := by
    filter_upwards [lo,hdiv.eventually lo] with n hn h
    have q := pow_le_pow_left₀ (show 0≤C*Real.sqrt (a n) by positivity) h 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at q
    push_cast
    nlinarith only [q,mul_le_mul_of_nonneg_left hn (sq_nonneg C)]
  have hd : 1/D < C^3/2 := (div_lt_iff₀ D0).mpr (by linarith)
  obtain ⟨d,hd1,hd2⟩ := exists_between hd
  have d0 : 0<d := lt_trans (by positivity) hd1
  have cd : 1<d*D := (div_lt_iff₀ D0).mp hd1
  have edge := big_jumps (show 2*d<C^3 by linarith) hJ hv
  obtain ⟨B,hB⟩ := potential_upper (f:=fun n : ℕ => -Real.sqrt n) (c:=-d)
    (fun n => Nat.sub_le _ _) rule (by filter_upwards [edge] with n hn; linarith)
  filter_upwards [(sqrtNat.const_mul_atTop (sub_pos.mpr cd)).eventually_ge_atTop B] with n hn
  change B ≤ (d*D-1)*Real.sqrt n at hn
  apply le_of_not_gt
  intro hf
  nlinarith only [hB n,hn,mul_lt_mul_of_pos_left hf d0]

theorem one_sided_limit {a : ℕ→ℕ} (rule : ∀ n, a (n+1)=a (n-a (a n)^2)+1)
    {K : ℝ} (K0 : 0<K) (hK : K^4=2)
    (side : (∀ C : ℝ, K<C → ∀ᶠ n : ℕ in atTop, (a n:ℝ) ≤ C*Real.sqrt n) ∨
      (∀ C : ℝ, 0<C → C<K → ∀ᶠ n : ℕ in atTop, C*Real.sqrt n ≤ a n)) :
    Tendsto (fun n : ℕ => (a n:ℝ)/Real.sqrt n) atTop (𝓝 K) := by
  have window :
      (∀ C : ℝ, K<C → ∀ᶠ n : ℕ in atTop, (a n:ℝ) ≤ C*Real.sqrt n) ∧
      (∀ C : ℝ, 0<C → C<K → ∀ᶠ n : ℕ in atTop, C*Real.sqrt n ≤ a n) := by
    rcases side with up|lo
    · refine ⟨up,?_⟩
      intro D D0 hD
      have hlt : K^3*D<2 := by nlinarith only [hK,mul_lt_mul_of_pos_left hD (show 0<K^3 by positivity)]
      have near : ∀ᶠ x : ℝ in 𝓝 K, x^3*D<2 :=
        (show ContinuousAt (fun x : ℝ => x^3*D) K by fun_prop).tendsto.eventually_lt_const hlt
      have pos : ∀ᶠ x : ℝ in 𝓝[>] K, K<x := self_mem_nhdsWithin
      obtain ⟨C,he,hC⟩ := ((near.filter_mono nhdsWithin_le_nhds).and pos).exists
      exact upper_forces_lower rule (K0.trans hC) D0 he (up _ hC)
    · refine ⟨?_,lo⟩
      intro D hD
      have hlt : 2<K^3*D := by nlinarith only [hK,mul_lt_mul_of_pos_left hD (show 0<K^3 by positivity)]
      have near : ∀ᶠ x : ℝ in 𝓝 K, 2<x^3*D :=
        (show ContinuousAt (fun x : ℝ => x^3*D) K by fun_prop).tendsto.eventually_const_lt hlt
      have pos : ∀ᶠ x : ℝ in 𝓝[<] K, x<K := self_mem_nhdsWithin
      have pos' : ∀ᶠ x : ℝ in 𝓝 K, 0<x := Filter.Tendsto.eventually_const_lt K0 tendsto_id
      obtain ⟨C,⟨he,hC⟩,hC'⟩ := (((near.and pos').filter_mono nhdsWithin_le_nhds).and pos).exists
      exact lower_forces_upper rule hC (K0.trans hD) he (lo _ hC hC')
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨c,hc1,hc2⟩ := exists_between (max_lt hb K0)
    filter_upwards [window.2 c ((le_max_right _ _).trans_lt hc1) hc2,eventually_ge_atTop 1] with n hn hn'
    have hp : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0<n by omega))
    exact ((le_max_left _ _).trans_lt hc1).trans_le ((le_div_iff₀ hp).mpr hn)
  · intro b hb
    obtain ⟨c,hc1,hc2⟩ := exists_between hb
    filter_upwards [window.1 c hc1,eventually_ge_atTop 1] with n hn hn'
    have hp : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0<n by omega))
    exact ((div_le_iff₀ hp).mpr hn).trans_lt hc2

theorem straddles {a : ℕ→ℕ} (rule : ∀ n, a (n+1)=a (n-a (a n)^2)+1)
    {K : ℝ} (K0 : 0<K) (hK : K^4=2) :
    (∀ C : ℝ, C<K → ∃ᶠ n : ℕ in atTop, C*Real.sqrt n < a n) ∧
    (∀ C : ℝ, K<C → ∃ᶠ n : ℕ in atTop, (a n:ℝ) < C*Real.sqrt n) := by
  constructor
  · intro C hC
    by_contra bad
    simp only [Filter.Frequently,not_not,not_lt] at bad
    have lim := one_sided_limit rule K0 hK (Or.inl (by
      intro D hD
      filter_upwards [bad] with n hn
      exact hn.trans (mul_le_mul_of_nonneg_right (hC.trans hD).le (Real.sqrt_nonneg _))))
    obtain ⟨n,⟨h1,h2⟩,hn⟩ := (((lim.eventually_const_lt hC).and bad).and (eventually_ge_atTop 1)).exists
    have hp : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0<n by omega))
    exact (not_lt_of_ge h2) ((lt_div_iff₀ hp).mp h1)
  · intro C hC
    by_contra bad
    simp only [Filter.Frequently,not_not,not_lt] at bad
    have lim := one_sided_limit rule K0 hK (Or.inr (by
      intro D _ hD
      filter_upwards [bad] with n hn
      exact (mul_le_mul_of_nonneg_right (hD.trans hC).le (Real.sqrt_nonneg _)).trans hn))
    obtain ⟨n,⟨h1,h2⟩,hn⟩ := (((lim.eventually_lt_const hC).and bad).and (eventually_ge_atTop 1)).exists
    have hp : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0<n by omega))
    exact (not_lt_of_ge h2) ((div_lt_iff₀ hp).mp h1)

theorem sqrt_bounded_iff {a : ℕ→ℕ} (rule : ∀ n, a (n+1)=a (n-a (a n)^2)+1) :
    (∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, (a n:ℝ) ≤ C*Real.sqrt n) ↔
      ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, C*Real.sqrt n ≤ a n := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨1/C^3,by positivity,upper_forces_lower rule hC (by positivity) ?_ h⟩
    field_simp
    nlinarith [pow_pos hC 3]
  · rintro ⟨C,hC,h⟩
    refine ⟨3/C^3,by positivity,lower_forces_upper rule hC (by positivity) ?_ h⟩
    field_simp
    nlinarith [pow_pos hC 3]


end NestedEnvelope

open Filter Real Topology
namespace NestedSquare

/-- It suffices to bound first passages of square levels. Between two
successive squares their ratio tends to one, and before attaining a larger
value the sequence necessarily visits the preceding square. -/
theorem square_passage_envelope {a T : ℕ → ℕ}
    (first : ∀ v n, v ≤ a n → T v ≤ n)
    (square : ∀ b : ℝ, 0<b → b<1/√(2:ℝ) →
      ∀ᶠ k : ℕ in atTop, b*(k:ℝ)^4 ≤ (T (k^2):ℝ))
    (C : ℝ) (hC : √(√(2:ℝ))<C) :
    ∀ᶠ n : ℕ in atTop, (a n:ℝ) ≤ C*√(n:ℝ) := by
  obtain ⟨D,hd,hcd⟩ := exists_between hC
  have root : 0<√(√(2:ℝ)) := by positivity
  have dp := root.trans hd
  have cp := dp.trans hcd
  have dr : √(2:ℝ)<D^2 := by
    nlinarith [Real.sq_sqrt (Real.sqrt_nonneg (2:ℝ)),sq_lt_sq' (by linarith : -D<√(√(2:ℝ))) hd]
  have bb : 1/D^2<1/√(2:ℝ) := one_div_lt_one_div_of_lt (by positivity) dr
  obtain ⟨K,threshold⟩ := eventually_atTop.mp (square (1/D^2) (by positivity) bb)
  obtain ⟨M,hm⟩ := exists_nat_gt (3*D/(C-D))
  let J := max 1 (max K M)
  have sj0 : 1≤J := le_max_left _ _
  have sj1 : K≤J := (le_max_left _ _).trans (le_max_right _ _)
  have sj2 : M≤J := (le_max_right _ _).trans (le_max_right _ _)
  have sqfar : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [sqfar.eventually_ge_atTop ((J:ℝ)^2/C)] with n far
  let k := (a n).sqrt
  by_cases hk : k<J
  · have sub : a n<J^2 := Nat.sqrt_lt'.mp hk
    have s : (a n:ℝ)<(J:ℝ)^2 := by exact_mod_cast sub
    exact s.le.trans (by simpa [mul_comm] using (div_le_iff₀ cp).mp far)
  have kj : J≤k := by omega
  have k0 : (1:ℝ)≤k := by exact_mod_cast (sj0.trans kj)
  have ti := threshold k (sj1.trans kj)
  have early : (T (k^2):ℝ)≤n := by exact_mod_cast first (k^2) n (Nat.sqrt_le' _)
  have ts : (k:ℝ)^4 ≤ (n:ℝ)*D^2 := by
    have h := (div_le_iff₀ (sq_pos_of_pos dp)).mp (show (k:ℝ)^4/D^2 ≤ (n:ℝ) by
      simpa [one_div,div_eq_mul_inv,mul_comm] using ti.trans early)
    exact h
  have dk : (k:ℝ)^2 ≤ D*√(n:ℝ) := by
    apply (sq_le_sq₀ (sq_nonneg _) (by positivity)).mp
    calc
      _ = (k:ℝ)^4 := by ring
      _ ≤ (n:ℝ)*D^2 := ts
      _ = (D*√(n:ℝ))^2 := by rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
  have mk : (M:ℝ)≤k := by exact_mod_cast (sj2.trans kj)
  have hk' := (div_lt_iff₀ (sub_pos.mpr hcd)).mp (hm.trans_le mk)
  have bump : D*((k:ℝ)+1)^2 ≤ C*(k:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hk'.le (by positivity : 0≤(k:ℝ)),
      mul_le_mul_of_nonneg_left k0 dp.le]
  have v : (a n:ℝ)<((k:ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' (a n))
  have ens := mul_le_mul_of_nonneg_left dk cp.le
  nlinarith [mul_lt_mul_of_pos_left v dp]

end NestedSquare

open Filter Real Topology
namespace NestedSquare

/-- A lower asymptotic bound on the first hit of a square level can
be tested with integer inequalities, without computing a square root. -/
theorem integer_square_test {T : ℕ → ℕ}
    (test : ∀ h : ℕ, ∃ K : ℕ, ∀ k≥K, h*k^8 ≤ (2*h+1)*(T (k^2))^2)
    (b : ℝ) (bp : 0<b) (bound : b<1/√(2:ℝ)) :
    ∀ᶠ k : ℕ in atTop, b*(k:ℝ)^4 ≤ (T (k^2):ℝ) := by
  have ls := (lt_div_iff₀ (by positivity : 0<√(2:ℝ))).mp bound
  have prod : (b*√(2:ℝ))^2<1 := by
    simpa using (sq_lt_sq₀ (by positivity : 0≤b*√(2:ℝ)) zero_le_one).mpr ls
  rw [mul_pow,Real.sq_sqrt (by norm_num)] at prod
  have small : 0<1-2*b^2 := by linarith
  obtain ⟨h,hh⟩ := exists_nat_gt (b^2/(1-2*b^2))
  have hb := (div_lt_iff₀ small).mp hh
  have coeff : (2*(h:ℝ)+1)*b^2≤h := by nlinarith only [hb]
  obtain ⟨K,lim⟩ := test h
  filter_upwards [eventually_ge_atTop K] with k hk
  have tk : (h:ℝ)*(k:ℝ)^8 ≤ (2*(h:ℝ)+1)*(T (k^2):ℝ)^2 := by exact_mod_cast lim k hk
  have total : (2*(h:ℝ)+1)*(b*(k:ℝ)^4)^2 ≤ (2*(h:ℝ)+1)*(T (k^2):ℝ)^2 := by
    calc
      _ = ((2*(h:ℝ)+1)*b^2)*(k:ℝ)^8 := by ring
      _ ≤ (h:ℝ)*(k:ℝ)^8 := mul_le_mul_of_nonneg_right coeff (by positivity)
      _ ≤ _ := tk
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  exact le_of_mul_le_mul_left total (by positivity)

end NestedSquare

open Filter Real Topology
namespace NestedSquare

/-- The integer test is also forced by the conjecture. Only the first
hitting times of square values are sampled. -/
theorem square_test_of_limit {a T : ℕ → ℕ}
    (mono : StrictMono T) (hit : ∀ v, a (T v)=v)
    {L : ℝ} (root : L^4=2)
    (lim : Tendsto (fun n : ℕ => (a n:ℝ)/√(n:ℝ)) atTop (𝓝 L)) :
    ∀ h : ℕ, ∃ K : ℕ, ∀ k≥K, h*k^8 ≤ (2*h+1)*(T (k^2))^2 := by
  have far : Tendsto (fun k : ℕ => T (k^2)) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro B
    filter_upwards [eventually_ge_atTop (B+1)] with k hk
    exact (show B≤k^2 by nlinarith).trans (mono.id_le _)
  intro h
  have lim4 := (tendsto_const_nhds (x:=(h:ℝ))).mul ((lim.pow 4).comp far)
  rw [root] at lim4
  apply eventually_atTop.mp
  filter_upwards [lim4.eventually_lt_const (by linarith : (h:ℝ)*2<2*h+1),
    eventually_ge_atTop 1] with k hk big
  change (h:ℝ)*((a (T (k^2)):ℝ)/√(T (k^2):ℝ))^4<2*h+1 at hk
  have tp : 0<(T (k^2):ℝ) := by exact_mod_cast (show 0<T (k^2) from
    lt_of_lt_of_le (pow_pos (by omega : 0<k) 2) (mono.id_le _))
  have ds : √(T (k^2):ℝ)^4=(T (k^2):ℝ)^2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt tp.le]
  rw [hit,Nat.cast_pow,div_pow,ds,show ((k:ℝ)^2)^4=(k:ℝ)^8 by ring,←mul_div_assoc] at hk
  exact_mod_cast ((div_lt_iff₀ (sq_pos_of_pos tp)).mp hk).le

end NestedSquare


open Filter Real Topology

/-- The asymptotic of the truncated recurrence is equivalent to the
one-sided integer test at the first passages of square levels. -/
theorem square_hit_equivalence {a T : ℕ → ℕ}
    (rule : ∀ n, a (n+1)=a (n-a (a n)^2)+1)
    (mono : StrictMono T) (hit : ∀ v, a (T v)=v)
    (first : ∀ v n, v ≤ a n → T v ≤ n) :
    Tendsto (fun n : ℕ => (a n:ℝ)/√(n:ℝ)) atTop (𝓝 (√(√(2:ℝ)))) ↔
      ∀ h : ℕ, ∃ K : ℕ, ∀ k≥K, h*k^8 ≤ (2*h+1)*(T (k^2))^2 := by
  have fourth : √(√(2:ℝ))^4=2 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (by norm_num)]
  constructor
  · exact NestedSquare.square_test_of_limit mono hit fourth
  · intro test
    apply NestedEnvelope.one_sided_limit rule (by positivity) fourth
    exact Or.inl (NestedSquare.square_passage_envelope first (NestedSquare.integer_square_test test))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399998.main := by
  intro safe delay
  obtain ⟨a,⟨zero,rule⟩,_⟩ := NestedSquare.canonical_unique
  obtain ⟨T,mono,hit,first,valid⟩ := NestedSquare.safety_record_tail zero rule
  refine ⟨a,zero,valid.mpr (safe a T zero rule hit first),rule,?_⟩
  have lim := (square_hit_equivalence rule mono hit first).mpr (delay a T zero rule hit first)
  have pos : 0<√(√(2:ℝ)) := by positivity
  have norm := lim.div_const (√(√(2:ℝ)))
  rw [div_self pos.ne'] at norm
  apply norm.congr
  intro n
  rw [div_div,mul_comm]

end OMA.R_oeis_a399998_R1
