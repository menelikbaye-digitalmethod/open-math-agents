import Mathlib

/-!
# Can Alice ever fare the worst in this variant of the truel game?

Source: https://mathoverflow.net/questions/359628

In this variant of the classic three-way duel (truel), three players Alice, Bob, and Carol take
turns shooting each other until only one survives. On a player's turn, the player may either shoot
either living opponent or pass, with an enforcer killing everyone if three consecutive passes occur.
Before the duel begins, three guns with hit probabilities $0 < g_1 < g_2 < g_3 < 1$ are drafted:
Alice chooses first, Bob chooses second, and Carol receives the remaining gun together with the
privilege of choosing the shooting order of the three players (1st, 2nd, and 3rd).

The question asks:
> Can there exist $g_1, g_2, g_3$ such that Alice has the lowest surviving probability among the
> three, given that everyone act to maximize his/her own surviving probability?

Answer formalized here: yes. There exist hit probabilities $0 < g_1 < g_2 < g_3 < 1$ and a
subgame-perfect equilibrium of the complete extensive-form game (gun draft, shooting-order choice,
and three-way duel with 3-consecutive-pass elimination) in which:
* every 3-way duel subgame has a unique Markov subgame-perfect equilibrium payoff vector `V`;
* Carol chooses an optimal shooting order of `{Alice, Bob, Carol}` after observing the draft;
* Bob chooses an optimal gun after observing Alice's choice;
* Alice chooses an optimal gun;
* Alice's resulting survival probability is strictly smaller than both Bob's and Carol's.

Encoding notes:
* In a 2-player duel with first shooter hit probability `p` and second shooter hit probability `q`
  (`0 < p, q < 1`), passing is strictly dominated by shooting, and the first shooter's survival
  probability is `duel p q = p / (p + q - p * q)` (the unique solution of
  `P = p + (1 - p) * (1 - q) * P`).
* In a 3-player duel with cyclic shooting order `o : Fin 3 ≃ Player`, states while all three
  players are alive are `(t, k) : Fin 3 × Fin 3`, where `o t` is the active player and `k` is the
  number of consecutive passes immediately preceding this turn (`0`, `1`, or `2`). Passing at
  `k = 2` triggers the 3-consecutive-pass enforcer and gives survival probability `0` to everyone.
* `IsTruelSPE` encodes exact Bellman survival-probability consistency together with one-shot
  deviation optimality for every active player at every state `(t, k)`.
-/

namespace OMA.S_mo_359628

/-- The three players in the truel variant. -/
inductive Player : Type
  | alice
  | bob
  | carol
  deriving DecidableEq

/-- The three available guns, ordered `g1 < g2 < g3` by hit probability. -/
inductive Gun : Type
  | g1
  | g2
  | g3
  deriving DecidableEq

/-- Available actions for the active player `o t` while all three players are alive. -/
inductive Action : Type
  | pass
  | shootNext
  | shootPrev
  deriving DecidableEq

/-- First-shooter survival probability in a 2-player duel with hit probabilities `p` (first)
and `q` (second). -/
noncomputable def duel (p q : ℝ) : ℝ :=
  p / (p + q - p * q)

/-- The remaining gun assigned to Carol when Alice chooses `gA` and Bob chooses `gB ≠ gA`. -/
def otherGun : Gun → Gun → Gun
  | .g1, .g2 => .g3
  | .g2, .g1 => .g3
  | .g1, .g3 => .g2
  | .g3, .g1 => .g2
  | .g2, .g3 => .g1
  | .g3, .g2 => .g1
  | g, _ => g

/-- Gun assignment to the three players given Alice's choice `gA` and Bob's choice `gB`. -/
def assignOf (gA gB : Gun) : Player → Gun
  | .alice => gA
  | .bob => gB
  | .carol => otherGun gA gB

/-- One-step expected survival probability of player `p` when active player `o t` takes action `a`
at consecutive-pass count `k`, given continuation survival probabilities `V`. -/
noncomputable def actionPayoff (hit : Gun → ℝ) (assign : Player → Gun) (o : Fin 3 ≃ Player)
    (V : Fin 3 → Fin 3 → Player → ℝ) (t k : Fin 3) (a : Action) (p : Player) : ℝ :=
  match a with
  | .pass => if k = 2 then 0 else V (t + 1) (k + 1) p
  | .shootNext =>
      let me := o t
      let prv := o (t + 2)
      let pm := hit (assign me)
      let pp := hit (assign prv)
      pm * (if p = prv then duel pp pm else if p = me then 1 - duel pp pm else 0) +
        (1 - pm) * V (t + 1) 0 p
  | .shootPrev =>
      let me := o t
      let nxt := o (t + 1)
      let pm := hit (assign me)
      let pn := hit (assign nxt)
      pm * (if p = nxt then duel pn pm else if p = me then 1 - duel pn pm else 0) +
        (1 - pm) * V (t + 1) 0 p

/-- `(π, V)` is a Markov subgame-perfect equilibrium of the 3-player duel with gun hit probabilities
`hit`, gun assignment `assign`, and cyclic shooting order `o` if `V` satisfies the exact Bellman
survival equations for `π` and no active player can strictly gain by a one-shot deviation at any
state `(t, k)`. -/
def IsTruelSPE (hit : Gun → ℝ) (assign : Player → Gun) (o : Fin 3 ≃ Player)
    (π : Fin 3 → Fin 3 → Action) (V : Fin 3 → Fin 3 → Player → ℝ) : Prop :=
  (∀ t k p, V t k p = actionPayoff hit assign o V t k (π t k) p) ∧
  (∀ t k a, actionPayoff hit assign o V t k a (o t) ≤ V t k (o t))

/-- **MathOverflow #359628**: There exist gun hit probabilities `0 < g₁ < g₂ < g₃ < 1` and a
subgame-perfect equilibrium of the draft, shooting-order, and 3-way truel game (with unique
Markov equilibrium payoff in every 3-way duel subgame) in which Alice has the strictly lowest
survival probability among all three players. -/
theorem main :
    ∃ (hit : Gun → ℝ)
      (truelPi : (gA gB : Gun) → gA ≠ gB → (Fin 3 ≃ Player) → Fin 3 → Fin 3 → Action)
      (truelV : (gA gB : Gun) → gA ≠ gB → (Fin 3 ≃ Player) → Fin 3 → Fin 3 → Player → ℝ)
      (carolOrder : (gA gB : Gun) → gA ≠ gB → (Fin 3 ≃ Player))
      (bobChoice : Gun → Gun) (hbob : ∀ gA, gA ≠ bobChoice gA)
      (aliceChoice : Gun),
      0 < hit .g1 ∧ hit .g1 < hit .g2 ∧ hit .g2 < hit .g3 ∧ hit .g3 < 1 ∧
      (∀ (gA gB : Gun) (hne : gA ≠ gB) (o : Fin 3 ≃ Player),
        IsTruelSPE hit (assignOf gA gB) o (truelPi gA gB hne o) (truelV gA gB hne o) ∧
        ∀ π' V', IsTruelSPE hit (assignOf gA gB) o π' V' →
          ∀ t k p, V' t k p = truelV gA gB hne o t k p) ∧
      (∀ (gA gB : Gun) (hne : gA ≠ gB) (o : Fin 3 ≃ Player),
        truelV gA gB hne o 0 0 .carol ≤
          truelV gA gB hne (carolOrder gA gB hne) 0 0 .carol) ∧
      (∀ (gA gB : Gun) (hne : gA ≠ gB),
        truelV gA gB hne (carolOrder gA gB hne) 0 0 .bob ≤
          truelV gA (bobChoice gA) (hbob gA)
            (carolOrder gA (bobChoice gA) (hbob gA)) 0 0 .bob) ∧
      (∀ (gA : Gun),
        truelV gA (bobChoice gA) (hbob gA)
          (carolOrder gA (bobChoice gA) (hbob gA)) 0 0 .alice ≤
          truelV aliceChoice (bobChoice aliceChoice) (hbob aliceChoice)
            (carolOrder aliceChoice (bobChoice aliceChoice) (hbob aliceChoice)) 0 0 .alice) ∧
      truelV aliceChoice (bobChoice aliceChoice) (hbob aliceChoice)
        (carolOrder aliceChoice (bobChoice aliceChoice) (hbob aliceChoice)) 0 0 .alice <
        truelV aliceChoice (bobChoice aliceChoice) (hbob aliceChoice)
          (carolOrder aliceChoice (bobChoice aliceChoice) (hbob aliceChoice)) 0 0 .bob ∧
      truelV aliceChoice (bobChoice aliceChoice) (hbob aliceChoice)
        (carolOrder aliceChoice (bobChoice aliceChoice) (hbob aliceChoice)) 0 0 .alice <
        truelV aliceChoice (bobChoice aliceChoice) (hbob aliceChoice)
          (carolOrder aliceChoice (bobChoice aliceChoice) (hbob aliceChoice)) 0 0 .carol := by
  sorry

end OMA.S_mo_359628
