import OMAStatements.S_oeis_a267969

-- Credit: @baenregod
/-!
The 526 starting values join three known orbits or one of 33 specified
representatives. The array records (representative, first time, second time)
and is checked against the original map. In particular all 56 positive
entries reach one of two named cycles. For a cycle above 526, multiplying its
odd and even steps gives 5^q < 2^e ≤ (2636/527)^q. Checking the possible
exponents and the small starting values excludes every other cycle with
period below 196. Neither residual hypothesis assumes divergence.
-/
namespace OMA.R_oeis_a267969_R1
open OMA.S_oeis_a267969 Function



def H1 : Prop := ∀ k ∈ ([7,21,25,37,41,45,55,71,81,85,87,117,121,157,165,201,217,265,287,301,311,341,345,357,415,421,425,437,461,485,497,501,521] : List ℕ), ∀ i : ℕ, T^[i] k ≠ 13 ∧ T^[i] k ≠ 17

/-- Every new periodic tail with least period at least 196 encountered by a
representative must lead to one of the three marked states. -/
def H2 : Prop := ∀ k ∈ ([7,21,25,37,41,45,55,71,81,85,87,117,121,157,165,201,217,265,287,301,311,341,345,357,415,421,425,437,461,485,497,501,521] : List ℕ), ∀ i p : ℕ, 196 ≤ p →
  T^[i+p] k = T^[i] k →
  (∀ q, 0<q → q<p → T^[i+q] k ≠ T^[i] k) →
  ∃ j : ℕ, T^[j] k = 1 ∨ T^[j] k = 13 ∨ T^[j] k = 17

theorem at_one (i : ℕ) : T^[i] 1 = 1 := iterate_fixed (by decide : T 1 = 1) i

private theorem backwards {x y : ℕ} (i : ℕ) (he : T^[i] x = y)
    (h : ReachesOtherCycle y) : ReachesOtherCycle x := by
  obtain ⟨⟨m,p,hp,hm⟩,hn⟩ := h
  constructor
  · refine ⟨m+i,p,hp,?_⟩
    rw [show m+i+p=m+p+i by omega, iterate_add_apply, iterate_add_apply T m i, he, hm]
  · intro j hj
    apply hn j
    calc
      T^[j] y = T^[j+i] x := by rw [iterate_add_apply, he]
      _ = T^[i] (T^[j] x) := by rw [Nat.add_comm, iterate_add_apply]
      _ = 1 := by rw [hj, at_one]

private theorem forwards {x y : ℕ} (i : ℕ) (he : T^[i] x = y)
    (h : ReachesOtherCycle x) : ReachesOtherCycle y := by
  obtain ⟨⟨m,p,hp,hm⟩,hn⟩ := h
  constructor
  · refine ⟨m,p,hp,?_⟩
    calc
      T^[m+p] y = T^[i] (T^[m+p] x) := by rw [← he, ← iterate_add_apply, Nat.add_comm, iterate_add_apply]
      _ = T^[i] (T^[m] x) := by rw [hm]
      _ = T^[m] y := by rw [← he, ← iterate_add_apply, Nat.add_comm, iterate_add_apply]
  · intro j hj
    exact hn (j+i) (by rw [iterate_add_apply, he, hj])

private theorem transfer (k j a b : ℕ) (h : T^[a] k = T^[b] j) :
    ReachesOtherCycle k ↔ ReachesOtherCycle j :=
  ⟨fun hk => backwards b rfl (h ▸ forwards a rfl hk),
   fun hj => backwards a rfl (h.symm ▸ forwards b rfl hj)⟩

private def run : ℕ → ℕ → ℕ
  | 0, x => x
  | i+1, x => run i (T x)

private theorem run_eq (i x : ℕ) : run i x = T^[i] x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih (T x)

private theorem cycle_works (k : ℕ) (h : T^[10] k = k)
    (hne : ∀ i : Fin 10, run i.val k ≠ 1) : ReachesOtherCycle k := by
  refine ⟨⟨0,10,by decide, h⟩,?_⟩
  intro i
  have hfix : T^[10*(i/10)] k = k := by
    rw [iterate_mul]; exact iterate_fixed h _
  have he : T^[i] k = T^[i%10] k := by
    conv_lhs => rw [← Nat.mod_add_div i 10, iterate_add_apply, hfix]
  rw [he, ← run_eq]
  exact hne ⟨_,Nat.mod_lt _ (by decide)⟩

private theorem ck13 : ReachesOtherCycle 13 :=
  cycle_works 13 (by decide) (by decide)
private theorem ck17 : ReachesOtherCycle 17 :=
  cycle_works 17 (by decide) (by decide)


-- A closed trajectory entirely above 526 needs at least 196 unaccelerated steps.
private theorem growth (n x : ℕ) (large : ∀ j < n, 527 ≤ T^[j] x) :
    ∃ q e : ℕ, q+e=n ∧
      5^q*x+q ≤ 2^e * T^[n] x ∧
      527^q * (2^e * T^[n] x) ≤ 2636^q*x := by
  induction n generalizing x with
  | zero => exact ⟨0,0,rfl,by simp,by simp⟩
  | succ n ih =>
    have hx : 527 ≤ x := large 0 (by omega)
    obtain ⟨q,e,hs,hl,hu⟩ := ih (T x) (fun j hj => by
      simpa only [iterate_succ_apply] using large (j+1) (by omega))
    rw [iterate_succ_apply]
    by_cases he : x % 2 = 0
    · have heq : 2*T x=x := by simp [T,he]; omega
      refine ⟨q,e+1,by omega,?_,?_⟩
      · rw [pow_succ]
        calc
          5^q*x+q = 5^q*(2*T x)+q := by rw [heq]
          _ ≤ 2*(5^q*T x+q) := by ring_nf; omega
          _ ≤ _ := by nlinarith [Nat.mul_le_mul_left 2 hl]
      · rw [pow_succ]
        calc
          _ = 2*(527^q*(2^e*T^[n] (T x))) := by ring
          _ ≤ 2*(2636^q*T x) := Nat.mul_le_mul_left 2 hu
          _ = 2636^q*(2*T x) := by ring
          _ = _ := by rw [heq]
    · have heq : T x = 5*x+1 := by simp [T,show 1<x by omega,show x%2=1 by omega]
      refine ⟨q+1,e,by omega,?_,?_⟩
      · rw [pow_succ]
        calc
          5^q*5*x+(q+1) ≤ 5^q*(T x)+q := by
            rw [heq]; have hpow : 0 < 5^q := by positivity
            nlinarith
          _ ≤ _ := hl
      · rw [pow_succ,pow_succ]
        calc
          _ = 527*(527^q*(2^e*T^[n] (T x))) := by ring
          _ ≤ 527*(2636^q*T x) := Nat.mul_le_mul_left 527 hu
          _ = 2636^q*(527*T x) := by ring
          _ ≤ 2636^q*(2636*x) := by
            apply Nat.mul_le_mul_left
            rw [heq]; omega
          _ = _ := by ring

-- For q odd steps, only the smallest exponent e with 5^q < 2^e needs testing.
set_option maxRecDepth 2000 in
private theorem ratios : (List.range 196).all (fun q =>
    let e := Nat.log2 (5^q) + 1
    decide (q = 0 ∨ 195 < q+e ∨ 2636^q < 527^q * 2^e)) = true := by
  decide +kernel

private theorem no_large_short (x p : ℕ) (hp : 0<p) (hs : p≤195)
    (hx : 527≤x) (large : ∀ j<p, 527 ≤ T^[j] x) (he : T^[p] x=x) : False := by
  obtain ⟨q,e,hpqe,hl,hu⟩ := growth p x large
  rw [he] at hl hu
  have hxpos : 0<x := by omega
  have hub : 527^q*2^e ≤ 2636^q :=
    Nat.le_of_mul_le_mul_right (by simpa only [Nat.mul_assoc] using hu) hxpos
  by_cases hq : q=0
  · subst q
    have : 1 < 2^e := by apply Nat.one_lt_two_pow; omega
    simp at hub
    omega
  have hlb : 5^q < 2^e := by
    by_contra! h
    have := Nat.mul_le_mul_right x h
    omega
  let f := Nat.log2 (5^q)+1
  have hfe : f ≤ e := by
    have hlog := (Nat.log_lt_of_lt_pow (b:=2) (y:=5^q) (by positivity) hlb)
    change Nat.log2 (5^q) + 1 ≤ e
    rw [Nat.log2_eq_log_two]
    omega
  have hc := List.all_eq_true.mp ratios q (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hc
  rcases hc with az|big|ratio
  · exact hq az
  · change 195 < q+f at big
    omega
  · change 2636^q < 527^q * 2^f at ratio
    exact (not_lt_of_ge hub) <| ratio.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hfe))

private def sees (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, x => f x || sees f n (T x)

private theorem sees_spec (f : ℕ → Bool) (n x : ℕ) :
    sees f n x = true ↔ ∃ j<n, f (T^[j] x) = true := by
  induction n generalizing x with
  | zero => simp [sees]
  | succ n ih =>
    rw [sees, Bool.or_eq_true, ih]
    constructor
    · rintro (h|⟨j,hj,h⟩)
      · exact ⟨0,by omega,h⟩
      · exact ⟨j+1,by omega,h⟩
    · rintro ⟨j,hj,h⟩
      cases j with
      | zero => exact Or.inl h
      | succ j => exact Or.inr ⟨j,by omega,h⟩

private def special (x : ℕ) : Bool := x == 1 || x == 13 || x == 17

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem small_check : (List.range 526).all (fun i =>
    let k := i+1
    sees special 10 k || !(sees (fun z => z == k) 195 (T k))) = true := by
  decide +kernel

private theorem tpos (i x : ℕ) (hx : 0<x) : 0<T^[i] x := by
  induction i generalizing x with
  | zero => exact hx
  | succ i ih =>
    rw [iterate_succ_apply]; apply ih
    unfold T; split <;> first | omega | split <;> omega

private theorem short_cycle {x p : ℕ} (hx : 0<x) (hp : 0<p) (hs : p≤195)
    (he : T^[p] x=x) : ∃ j, special (T^[j] x) = true := by
  by_cases large : ∀ j<p, 527 ≤ T^[j] x
  · exact (no_large_short x p hp hs (large 0 hp) large he).elim
  push Not at large
  obtain ⟨a,ha,hy⟩ := large
  let y := T^[a] x
  have hypos : 0<y := tpos a x hx
  have hylt : y<527 := hy
  have hper : T^[p] y=y := by
    change T^[p] (T^[a] x) = T^[a] x
    rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, he]
  have hhit : sees (fun z => z == y) 195 (T y) = true := by
    apply (sees_spec ..).mpr
    refine ⟨p-1,by omega,?_⟩
    have hiter : T^[p-1] (T y) = y := by
      rw [← iterate_succ_apply, show (p-1).succ=p by omega, hper]
    simp [hiter]
  have cert := List.all_eq_true.mp small_check (y-1) (List.mem_range.mpr (by omega))
  rw [show y-1+1=y by omega] at cert
  simp only [hhit,Bool.not_true,Bool.or_false] at cert
  obtain ⟨j,-,hspec⟩ := (sees_spec ..).mp cert
  exact ⟨j+a,by simpa only [iterate_add_apply] using hspec⟩

private theorem residual {k : ℕ} (hk : k ∈ ([7,21,25,37,41,45,55,71,81,85,87,117,121,157,165,201,217,265,287,301,311,341,345,357,415,421,425,437,461,485,497,501,521] : List ℕ)) (h1 : H1) (h2 : H2) : ¬ ReachesOtherCycle k := by
  rintro ⟨⟨i,p,hp,he⟩,hn⟩
  let x := T^[i] k
  have hex : ∃ t : ℕ, 0<t ∧ T^[t] x=x := ⟨p,hp,by simpa [x, Nat.add_comm i p, iterate_add_apply] using he⟩
  let t := Nat.find hex
  obtain ⟨ht,hret⟩ := Nat.find_spec hex
  have mark : ∃ j : ℕ, T^[j] k = 1 ∨ T^[j] k = 13 ∨ T^[j] k = 17 := by
    by_cases hbig : 196 ≤ t
    · apply h2 k hk i t hbig
      · simpa [x,Nat.add_comm i t,iterate_add_apply] using hret
      · intro q hq hlt hrep
        apply Nat.find_min hex hlt
        exact ⟨hq,by simpa [x,Nat.add_comm i q,iterate_add_apply] using hrep⟩
    · have hk0 : 0 < k := by
        by_contra! hz
        have : k=0 := by omega
        subst k
        exact (by decide : 0 ∉ ([7,21,25,37,41,45,55,71,81,85,87,117,121,157,165,201,217,265,287,301,311,341,345,357,415,421,425,437,461,485,497,501,521] : List ℕ)) hk
      obtain ⟨j,hj⟩ := short_cycle (tpos i k hk0) ht (show t≤195 by omega) hret
      refine ⟨j+i,?_⟩
      simpa [special, x, iterate_add_apply, or_assoc] using hj
  obtain ⟨j,h|h|h⟩ := mark
  · exact hn j h
  · exact (h1 k hk j).1 h
  · exact (h1 k hk j).2 h

private def witnesses : Array (ℕ × ℕ × ℕ) := #[
  (0,0,0),(1,0,0),(1,1,0),(1,5,0),(1,2,0),(13,1,9),(1,6,0),
  (7,0,0),(1,3,0),(7,0,3),(13,2,9),(7,4,0),(1,7,0),(13,0,0),
  (7,1,0),(1,14,0),(1,4,0),(17,0,0),(7,0,2),(1,11,0),(13,3,9),
  (21,0,0),(7,5,0),(7,0,5),(1,8,0),(25,0,0),(13,0,9),(17,0,6),
  (7,2,0),(7,0,8),(1,15,0),(25,0,13),(1,5,0),(13,0,2),(17,0,9),
  (7,9,0),(7,0,1),(37,0,0),(1,12,0),(25,0,16),(13,4,9),(41,0,0),
  (21,1,0),(17,0,2),(7,6,0),(45,0,0),(7,0,4),(37,7,0),(1,9,0),
  (25,0,19),(25,1,0),(1,9,0),(13,0,8),(21,0,2),(17,0,5),(55,0,0),
  (7,3,0),(7,13,0),(7,0,7),(37,4,0),(1,16,0),(21,63,5),(25,0,12),
  (25,0,2),(1,6,0),(1,16,0),(13,0,1),(21,5,0),(17,0,8),(55,0,3),
  (7,10,0),(71,0,0),(7,1,1),(7,0,10),(37,1,0),(37,11,0),(1,13,0),
  (25,0,25),(25,0,15),(25,0,5),(13,5,9),(81,0,0),(41,1,0),(13,0,4),
  (21,2,0),(85,0,0),(17,0,1),(87,0,0),(7,7,0),(71,0,3),(45,1,0),
  (7,17,0),(7,1,4),(37,0,2),(37,8,0),(81,1,34),(1,10,0),(1,20,0),
  (25,0,18),(25,0,8),(25,2,0),(41,0,12),(1,10,0),(41,0,2),(13,0,7),
  (13,101,5),(21,0,1),(21,9,0),(17,0,4),(87,0,3),(55,1,0),(87,7,0),
  (7,4,0),(45,0,2),(7,14,0),(7,5,1),(7,0,6),(117,0,0),(37,5,0),
  (81,0,36),(1,17,0),(121,0,0),(21,64,5),(25,0,21),(25,0,11),(21,74,5),
  (25,0,1),(81,0,6),(1,7,0),(41,0,5),(1,17,0),(41,5,0),(13,1,1),
  (21,0,4),(21,6,0),(7,68,4),(17,0,7),(1,37,0),(55,0,2),(87,4,0),
  (7,11,0),(55,9,1),(71,1,0),(7,11,0),(7,2,1),(71,11,0),(7,0,9),
  (7,5,4),(37,2,0),(81,0,39),(37,12,0),(25,0,34),(1,14,0),(21,61,5),
  (25,0,24),(1,24,0),(25,0,14),(157,0,0),(25,0,4),(81,0,9),(13,6,9),
  (25,7,1),(81,1,0),(1,14,0),(41,2,0),(165,0,0),(13,0,3),(87,0,19),
  (21,3,0),(7,65,4),(85,1,0),(21,13,0),(17,1,1),(55,0,5),(87,1,0),
  (1,44,0),(7,8,0),(45,0,8),(71,0,2),(7,8,0),(45,2,0),(13,38,1),
  (7,18,0),(7,0,12),(7,2,4),(13,48,1),(37,0,1),(117,4,0),(37,9,0),
  (25,0,37),(81,2,34),(117,14,0),(1,11,0),(25,0,27),(1,21,0),(21,68,5),
  (25,0,17),(81,97,16),(25,0,7),(81,0,12),(25,3,0),(201,0,0),(41,0,11),
  (81,0,2),(1,11,0),(25,20,17),(41,0,1),(81,8,0),(13,0,6),(87,0,22),
  (13,102,5),(13,5,1),(21,1,1),(85,0,2),(21,10,0),(13,112,5),(17,0,3),
  (217,0,0),(87,0,2),(1,41,0),(55,2,0),(25,53,20),(87,8,0),(71,0,5),
  (7,5,0),(7,15,0),(45,0,1),(71,5,0),(7,15,0),(7,0,15),(7,6,1),
  (45,10,1),(7,1,6),(37,0,4),(117,1,0),(7,9,4),(37,6,0),(121,0,9),
  (81,0,35),(117,11,0),(1,18,0),(7,26,1),(121,1,0),(1,18,0),(21,65,5),
  (13,69,5),(25,0,20),(37,26,0),(25,0,10),(81,0,15),(21,75,5),(157,4,0),
  (25,1,1),(41,0,14),(81,0,5),(25,14,14),(1,8,0),(201,7,0),(41,0,4),
  (81,5,0),(1,18,0),(25,24,14),(41,6,0),(13,99,5),(13,2,1),(265,0,0),
  (21,0,3),(87,0,15),(21,7,0),(13,109,5),(7,69,4),(21,8,1),(17,1,7),
  (87,0,5),(1,38,0),(17,5,1),(55,0,1),(45,0,14),(87,5,0),(71,0,8),
  (7,12,0),(41,36,0),(55,10,1),(45,0,4),(71,2,0),(25,78,38),(7,12,0),
  (287,0,0),(7,3,1),(45,7,1),(71,12,0),(7,22,0),(7,1,9),(117,0,2),
  (7,6,4),(55,30,1),(37,3,0),(71,22,0),(81,0,38),(117,8,0),(37,13,0),
  (301,0,0),(25,0,33),(121,0,2),(1,15,0),(87,1,59),(21,62,5),(1,15,0),
  (25,0,23),(37,23,0),(1,25,0),(311,0,0),(25,1,14),(21,72,5),(157,1,0),
  (81,101,16),(25,0,3),(25,25,38),(81,0,8),(25,11,14),(13,7,9),(157,11,0),
  (25,8,1),(41,0,7),(81,2,0),(45,57,1),(1,15,0),(87,0,28),(41,3,0),
  (13,96,5),(165,1,0),(81,12,0),(13,1,3),(21,0,6),(87,0,18),(41,13,0),
  (21,4,0),(41,14,1),(7,66,4),(21,5,1),(85,2,0),(341,0,0),(21,14,0),
  (1,35,0),(17,2,1),(345,0,0),(55,0,4),(217,4,0),(87,2,0),(71,0,11),
  (1,45,0),(287,0,13),(7,9,0),(55,7,1),(45,0,7),(87,12,0),(71,0,1),
  (357,0,0),(7,9,0),(287,0,3),(45,3,0),(25,1,57),(13,39,1),(71,9,0),
  (7,19,0),(71,13,4),(7,0,11),(287,7,0),(7,3,4),(55,27,1),(13,49,1),
  (7,5,6),(37,1,1),(81,0,41),(117,5,0),(157,1,23),(37,10,0),(7,20,1),
  (25,0,36),(121,0,5),(81,3,34),(7,39,0),(117,15,0),(21,59,5),(1,12,0),
  (301,7,0),(25,0,26),(121,5,0),(1,22,0),(311,0,3),(21,69,5),(7,49,0),
  (25,1,17),(157,0,2),(81,98,16),(37,30,0),(25,0,6),(1,32,0),(81,0,11),
  (25,8,14),(25,4,0),(25,11,17),(201,1,0),(25,5,1),(41,0,10),(217,1,30),
  (81,0,1),(21,0,19),(1,12,0),(87,0,31),(25,21,17),(201,11,0),(41,1,1),
  (165,0,2),(81,9,0),(415,0,0),(13,0,5),(1,22,0),(87,0,21),(41,10,0),
  (13,103,5),(421,0,0),(13,6,1),(7,63,4),(21,2,1),(425,0,0),(85,0,1),
  (87,0,11),(21,11,0),(1,32,0),(13,113,5),(41,21,1),(17,1,3),(55,0,7),
  (217,1,0),(17,5,7),(87,0,1),(437,0,0),(1,42,0),(287,0,16),(55,3,0),
  (41,31,1),(25,54,20),(45,0,10),(87,9,0),(37,1,24),(71,0,4),(437,10,0),
  (7,6,0),(287,0,6),(7,16,0),(55,14,1),(45,1,1),(13,36,1),(71,6,0),
  (87,19,0),(7,16,0),(13,40,5),(7,0,14),(287,4,0),(7,7,1),(461,0,0),
  (45,11,1),(13,46,1),(7,2,6),(87,29,0),(37,0,3),(7,5,9),(117,2,0),
  (157,0,25),(7,10,4),(37,16,112),(37,7,0),(25,0,39),(121,0,8),(71,26,0),
  (81,0,34),(87,0,64),(117,12,0),(21,56,5),(1,19,0),(37,17,0),(7,27,1),
  (25,0,29),(121,2,0),(485,0,0),(1,19,0),(81,0,24),(21,66,5),(7,46,0),
  (13,70,5),(1,19,0),(25,1,20),(81,95,16),(37,27,0),(121,12,0),(25,0,9),
  (497,0,0),(81,0,14),(25,5,14),(21,76,5),(501,0,0),(157,5,0),(201,0,2),
  (25,2,1),(7,40,4),(41,0,13),(25,29,38),(81,0,4),(21,0,22),(25,15,14),
  (21,86,5),(1,9,0),(25,18,17),(201,8,0),(25,12,1),(41,0,3),(7,50,4),
  (81,6,0),(415,0,3),(1,19,0),(521,0,0),(25,25,14),(87,0,24),(41,7,0),
  (25,28,17),(13,100,5)
]

private def valid (k : ℕ) : Bool :=
  let (r,a,b) := witnesses[k]?.getD (0,0,0)
  run a k == run b r &&
    (if data.contains k then r == 13 || r == 17 else r == 1 || ([7,21,25,37,41,45,55,71,81,85,87,117,121,157,165,201,217,265,287,301,311,341,345,357,415,421,425,437,461,485,497,501,521] : List ℕ).contains r)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem table_checked : (List.range 526).all (fun i => valid (i+1)) = true := by
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267969.main := by
  intro h1 h2 k hlo hhi
  have ok := List.all_eq_true.mp table_checked (k-1) (List.mem_range.mpr (by omega))
  rw [show k-1+1=k by omega] at ok
  unfold valid at ok
  generalize ht : witnesses[k]?.getD (0,0,0) = t at ok
  obtain ⟨r,a,b⟩ := t
  simp only [Bool.and_eq_true, beq_iff_eq, run_eq] at ok
  obtain ⟨he,hr⟩ := ok
  have equiv := transfer k r a b he
  by_cases mem : k ∈ data
  · simp [mem] at hr
    refine ⟨fun _ => mem, fun _ => equiv.mpr ?_⟩
    rcases hr with h|h
    · simpa [h] using ck13
    · simpa [h] using ck17
  · simp [mem] at hr
    refine ⟨fun h => ?_, fun h => (mem h).elim⟩
    have h' := equiv.mp h
    rcases hr with h0|hs
    · subst r
      exact (h'.2 0 rfl).elim
    · exact (residual (k:=r) (by simpa using hs) h1 h2 h').elim

end OMA.R_oeis_a267969_R1
