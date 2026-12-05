import Mathlib

/-!
# Outcome of perfectly played chess

Source: https://en.wikipedia.org/wiki/first-move_advantage_in_chess
Credit: @chalu72

The source asks for the outcome of a game of chess in which both players play perfectly: a win
for White, a win for Black, or a draw. It reports that the view that such a game should end in a
draw prevails, and that chess has not been solved. `main` states this prevailing answer: from the
initial position each player can guarantee at least a draw. By determinacy of finite games its
negation says that one of the players can force a win.

The source names no rulebook; the standard reading is the FIDE Laws of Chess (articles 3, 5 and 9),
which are formalized here in full:

* moves of all pieces, castling, en passant, promotion; a move may not leave the own king in check;
* checkmate wins; stalemate and a dead position (no checkmate reachable by legal moves) are draws;
* the game is drawn automatically when the same position has appeared five times, or after 75 moves
  by each player without a pawn move or a capture (150 half-moves); checkmate takes precedence;
* the player having the move may claim a draw when the same position has appeared three times or
  50 moves by each player were made without a pawn move or a capture (100 half-moves), or when a
  legal move of that player would bring this about.

Positions are the same (article 9.2.3) when the same player has the move, pieces of the same kind
and colour occupy the same squares and the possible moves are the same: same castling rights and
same possible en passant captures.

Resignation, draws by agreement and the clock are left out: they need the consent or the fault of
a player and do not change what a player can guarantee.

Squares are pairs (file, rank) with (0, 0) = a1, (4, 0) = e1 and (7, 7) = h8.
-/

namespace OMA.S_wp_first_move_advantage_in_chess

inductive Color where
  | white
  | black
  deriving DecidableEq

def Color.other : Color → Color
  | .white => .black
  | .black => .white

inductive Kind where
  | king
  | queen
  | rook
  | bishop
  | knight
  | pawn
  deriving DecidableEq

structure Piece where
  color : Color
  kind : Kind
  deriving DecidableEq

abbrev Square := Fin 8 × Fin 8

abbrev Board := Square → Option Piece

def fileOf (s : Square) : ℤ := (s.1.val : ℤ)

def rankOf (s : Square) : ℤ := (s.2.val : ℤ)

def fileDist (a c : Square) : ℕ := (fileOf a - fileOf c).natAbs

def rankDist (a c : Square) : ℕ := (rankOf a - rankOf c).natAbs

/-- The rank on which the pieces of a colour start. -/
def homeRank : Color → Fin 8
  | .white => 0
  | .black => 7

/-- The rank on which the pawns of a colour start. -/
def pawnRank : Color → Fin 8
  | .white => 1
  | .black => 6

/-- The rank a pawn of this colour passes over when it advances two squares. -/
def passedRank : Color → Fin 8
  | .white => 2
  | .black => 5

/-- The rank on which a pawn of this colour is promoted. -/
def lastRank : Color → Fin 8
  | .white => 7
  | .black => 0

/-- The direction in which the pawns of a colour advance. -/
def forward : Color → ℤ
  | .white => 1
  | .black => -1

/-- `m` lies strictly between `a` and `c` on a common rank, file or diagonal. -/
def Between (a m c : Square) : Prop :=
  ∃ dx dy k n : ℤ, dx.natAbs ≤ 1 ∧ dy.natAbs ≤ 1 ∧ 0 < k ∧ k < n ∧
    fileOf m = fileOf a + k * dx ∧ rankOf m = rankOf a + k * dy ∧
    fileOf c = fileOf a + n * dx ∧ rankOf c = rankOf a + n * dy

/-- No piece stands strictly between `a` and `c`. -/
def Clear (b : Board) (a c : Square) : Prop := ∀ m, Between a m c → b m = none

def RookLine (a c : Square) : Prop := a ≠ c ∧ (fileOf a = fileOf c ∨ rankOf a = rankOf c)

def BishopLine (a c : Square) : Prop := a ≠ c ∧ fileDist a c = rankDist a c

def KnightJump (a c : Square) : Prop :=
  (fileDist a c = 1 ∧ rankDist a c = 2) ∨ (fileDist a c = 2 ∧ rankDist a c = 1)

def KingStep (a c : Square) : Prop := a ≠ c ∧ fileDist a c ≤ 1 ∧ rankDist a c ≤ 1

/-- `c` is diagonally in front of `a`, on an adjacent file, for a pawn of colour `col`. -/
def PawnDiagonal (col : Color) (a c : Square) : Prop :=
  fileDist a c = 1 ∧ rankOf c = rankOf a + forward col

/-- The piece `pc` standing on `a` attacks the square `c` (articles 3.1 to 3.8). A piece attacks
a square even when it is pinned. For king, queen, rook, bishop and knight these are also the
squares the piece may move to, castling aside. -/
def Reaches (b : Board) (pc : Piece) (a c : Square) : Prop :=
  match pc.kind with
  | .king => KingStep a c
  | .queen => (RookLine a c ∨ BishopLine a c) ∧ Clear b a c
  | .rook => RookLine a c ∧ Clear b a c
  | .bishop => BishopLine a c ∧ Clear b a c
  | .knight => KnightJump a c
  | .pawn => PawnDiagonal pc.color a c

/-- The square `c` is attacked by a piece of colour `attacker`. -/
def Attacked (b : Board) (attacker : Color) (c : Square) : Prop :=
  ∃ a pc, b a = some pc ∧ pc.color = attacker ∧ Reaches b pc a c

/-- The king of colour `col` is in check. -/
def InCheck (b : Board) (col : Color) : Prop :=
  ∃ k, b k = some ⟨col, .king⟩ ∧ Attacked b col.other k

/-- A position: the board, the player having the move, the castling rights of each colour (the
king and the rook of that side have not moved) and, right after a pawn advanced two squares, the
square it passed over. -/
structure Position where
  board : Board
  turn : Color
  castleShort : Color → Bool
  castleLong : Color → Bool
  enPassant : Option Square

/-- A move: origin, destination and, for a pawn reaching the last rank, the new piece. Castling
is the move of the king by two squares; capturing en passant is the diagonal move of the pawn. -/
structure Move where
  src : Square
  dst : Square
  promotion : Option Kind

/-- Pawn moves (article 3.7): one square forward, two squares forward from the starting rank,
capture diagonally forward, capture en passant; promotion exactly on the last rank. -/
def PawnMove (p : Position) (m : Move) : Prop :=
  ((fileOf m.dst = fileOf m.src ∧ rankOf m.dst = rankOf m.src + forward p.turn ∧
      p.board m.dst = none) ∨
    (fileOf m.dst = fileOf m.src ∧ m.src.2 = pawnRank p.turn ∧
      rankOf m.dst = rankOf m.src + 2 * forward p.turn ∧
      p.board m.dst = none ∧ p.board (m.src.1, passedRank p.turn) = none) ∨
    (PawnDiagonal p.turn m.src m.dst ∧
      ((∃ q, p.board m.dst = some q ∧ q.color = p.turn.other) ∨ p.enPassant = some m.dst))) ∧
  (if m.dst.2 = lastRank p.turn then
      m.promotion = some .queen ∨ m.promotion = some .rook ∨
        m.promotion = some .bishop ∨ m.promotion = some .knight
    else m.promotion = none)

/-- Castling on the king's side (article 3.8.2). -/
def CastleShort (p : Position) (m : Move) : Prop :=
  m.src = (4, homeRank p.turn) ∧ m.dst = (6, homeRank p.turn) ∧ p.castleShort p.turn = true ∧
  p.board (4, homeRank p.turn) = some ⟨p.turn, .king⟩ ∧
  p.board (7, homeRank p.turn) = some ⟨p.turn, .rook⟩ ∧
  p.board (5, homeRank p.turn) = none ∧ p.board (6, homeRank p.turn) = none ∧
  ¬ Attacked p.board p.turn.other (4, homeRank p.turn) ∧
  ¬ Attacked p.board p.turn.other (5, homeRank p.turn) ∧
  ¬ Attacked p.board p.turn.other (6, homeRank p.turn)

/-- Castling on the queen's side (article 3.8.2). -/
def CastleLong (p : Position) (m : Move) : Prop :=
  m.src = (4, homeRank p.turn) ∧ m.dst = (2, homeRank p.turn) ∧ p.castleLong p.turn = true ∧
  p.board (4, homeRank p.turn) = some ⟨p.turn, .king⟩ ∧
  p.board (0, homeRank p.turn) = some ⟨p.turn, .rook⟩ ∧
  p.board (1, homeRank p.turn) = none ∧ p.board (2, homeRank p.turn) = none ∧
  p.board (3, homeRank p.turn) = none ∧
  ¬ Attacked p.board p.turn.other (4, homeRank p.turn) ∧
  ¬ Attacked p.board p.turn.other (3, homeRank p.turn) ∧
  ¬ Attacked p.board p.turn.other (2, homeRank p.turn)

/-- The move obeys the rules of movement; the safety of the own king is not yet considered. -/
def PseudoLegal (p : Position) (m : Move) : Prop :=
  ∃ pc, p.board m.src = some pc ∧ pc.color = p.turn ∧
    (∀ q, p.board m.dst = some q → q.color ≠ p.turn) ∧
    (if pc.kind = .pawn then PawnMove p m
      else m.promotion = none ∧
        (Reaches p.board pc m.src m.dst ∨
          (pc.kind = .king ∧ (CastleShort p m ∨ CastleLong p m))))

/-- The position after a move. -/
def play (p : Position) (m : Move) : Position where
  board :=
    let moved : Option Piece := (p.board m.src).map fun pc =>
      match m.promotion with
      | some k => ⟨pc.color, k⟩
      | none => pc
    let b1 : Board := Function.update (Function.update p.board m.src none) m.dst moved
    -- en passant: a pawn moves diagonally to an empty square, the pawn beside it is removed
    let b2 : Board :=
      if p.board m.src = some ⟨p.turn, .pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
        Function.update b1 (m.dst.1, m.src.2) none
      else b1
    -- castling: the rook is put on the square the king has crossed
    if p.board m.src = some ⟨p.turn, .king⟩ ∧ m.src = (4, homeRank p.turn) ∧
        m.dst = (6, homeRank p.turn) then
      Function.update (Function.update b2 (7, homeRank p.turn) none) (5, homeRank p.turn)
        (some ⟨p.turn, .rook⟩)
    else if p.board m.src = some ⟨p.turn, .king⟩ ∧ m.src = (4, homeRank p.turn) ∧
        m.dst = (2, homeRank p.turn) then
      Function.update (Function.update b2 (0, homeRank p.turn) none) (3, homeRank p.turn)
        (some ⟨p.turn, .rook⟩)
    else b2
  turn := p.turn.other
  castleShort := fun col =>
    p.castleShort col && decide (m.src ≠ (4, homeRank col) ∧ m.src ≠ (7, homeRank col) ∧
      m.dst ≠ (7, homeRank col))
  castleLong := fun col =>
    p.castleLong col && decide (m.src ≠ (4, homeRank col) ∧ m.src ≠ (0, homeRank col) ∧
      m.dst ≠ (0, homeRank col))
  enPassant :=
    if p.board m.src = some ⟨p.turn, .pawn⟩ ∧ m.src.2 = pawnRank p.turn ∧
        rankDist m.src m.dst = 2 then
      some (m.src.1, passedRank p.turn)
    else none

/-- A legal move: it obeys the rules of movement and does not leave the own king in check. -/
def Legal (p : Position) (m : Move) : Prop :=
  PseudoLegal p m ∧ ¬ InCheck (play p m).board p.turn

def Checkmate (p : Position) : Prop := InCheck p.board p.turn ∧ ¬ ∃ m, Legal p m

def Stalemate (p : Position) : Prop := ¬ InCheck p.board p.turn ∧ ¬ ∃ m, Legal p m

/-- `q` arises from `p` by one legal move. -/
def Next (p q : Position) : Prop := ∃ m, Legal p m ∧ play p m = q

/-- Dead position (article 5.2.2): no series of legal moves leads to a checkmate. -/
def Dead (p : Position) : Prop := ¬ ∃ q, Relation.ReflTransGen Next p q ∧ Checkmate q

/-- The pawn that has just advanced two squares can be captured en passant on `s`. -/
def EnPassantPossible (p : Position) (s : Square) : Prop :=
  p.enPassant = some s ∧
    ∃ m, Legal p m ∧ m.dst = s ∧ p.board m.src = some ⟨p.turn, .pawn⟩

/-- The same position in the sense of article 9.2.3. -/
def Same (p q : Position) : Prop :=
  p.board = q.board ∧ p.turn = q.turn ∧ p.castleShort = q.castleShort ∧
  p.castleLong = q.castleLong ∧ ∀ s, EnPassantPossible p s ↔ EnPassantPossible q s

/-- A game in progress: the current position, the number of half-moves made since the last pawn
move or capture, and the earlier positions, the most recent first. -/
structure Game where
  pos : Position
  clock : ℕ
  earlier : List Position

/-- The game after a move of the player having the move. -/
def Game.next (g : Game) (m : Move) : Game where
  pos := play g.pos m
  clock :=
    if g.pos.board m.src = some ⟨g.pos.turn, .pawn⟩ ∨ g.pos.board m.dst ≠ none then 0
    else g.clock + 1
  earlier := g.pos :: g.earlier

/-- The current position has appeared at least `n` times in the game, itself included. -/
def Repeated (n : ℕ) (g : Game) : Prop :=
  ∃ l : List Position, l.Sublist (g.pos :: g.earlier) ∧ l.length = n ∧ ∀ q ∈ l, Same g.pos q

inductive Outcome where
  | whiteWins
  | blackWins
  | draw

def winOf : Color → Outcome
  | .white => .whiteWins
  | .black => .blackWins

/-- The game is over with outcome `o`: checkmate (article 5.1.1), or else stalemate, dead position
(5.2), fivefold repetition or the 75-move rule (9.6). -/
def Ended (g : Game) (o : Outcome) : Prop :=
  (Checkmate g.pos ∧ o = winOf g.pos.turn.other) ∨
  (¬ Checkmate g.pos ∧ o = .draw ∧
    (Stalemate g.pos ∨ Dead g.pos ∨ Repeated 5 g ∨ 150 ≤ g.clock))

/-- The player having the move may claim a draw (articles 9.2 and 9.3): threefold repetition or
the 50-move rule holds already, or will hold after a legal move of that player. -/
def CanClaimDraw (g : Game) : Prop :=
  Repeated 3 g ∨ 100 ≤ g.clock ∨
    ∃ m, Legal g.pos m ∧ (Repeated 3 (g.next m) ∨ 100 ≤ (g.next m).clock)

/-- Player `c` has a strategy from `g` such that every game played according to it ends, with an
outcome satisfying `goal`, whatever the opponent does. -/
inductive Guarantees (c : Color) (goal : Outcome → Prop) : Game → Prop where
  | ended {g : Game} {o : Outcome} : Ended g o → goal o → Guarantees c goal g
  | claim {g : Game} : (∀ o, ¬ Ended g o) → g.pos.turn = c → CanClaimDraw g → goal .draw →
      Guarantees c goal g
  | move {g : Game} (m : Move) : (∀ o, ¬ Ended g o) → g.pos.turn = c → Legal g.pos m →
      Guarantees c goal (g.next m) → Guarantees c goal g
  | reply {g : Game} : (∀ o, ¬ Ended g o) → g.pos.turn ≠ c → (CanClaimDraw g → goal .draw) →
      (∀ m, Legal g.pos m → Guarantees c goal (g.next m)) → Guarantees c goal g

/-- The pieces on the first and the last rank, from the a-file to the h-file. -/
def backRank (file : Fin 8) : Kind :=
  match file.val with
  | 0 => .rook
  | 1 => .knight
  | 2 => .bishop
  | 3 => .queen
  | 4 => .king
  | 5 => .bishop
  | 6 => .knight
  | _ => .rook

def initialBoard : Board := fun s =>
  if s.2 = 0 then some ⟨.white, backRank s.1⟩
  else if s.2 = 1 then some ⟨.white, .pawn⟩
  else if s.2 = 6 then some ⟨.black, .pawn⟩
  else if s.2 = 7 then some ⟨.black, backRank s.1⟩
  else none

/-- The start of a game: the initial position, White to move, all castling rights. -/
def initial : Game where
  pos :=
    { board := initialBoard
      turn := .white
      castleShort := fun _ => true
      castleLong := fun _ => true
      enPassant := none }
  clock := 0
  earlier := []

theorem main :
    Guarantees .white (fun o => o ≠ .blackWins) initial ∧
    Guarantees .black (fun o => o ≠ .whiteWins) initial := by
  sorry

end OMA.S_wp_first_move_advantage_in_chess
