import Rotation.Model
namespace Rotation
open Layout
abbrev Column := Fin 8
def sample (i : Q) : Layout :=
  match i.val with
  | 0 => c
  | 1 => c
  | 2 => (node c (node d c))
  | 3 => c
  | 4 => (node c (node d c))
  | 5 => c
  | 6 => (node (node c d) (node d c))
  | 7 => (node c (node d c))
  | 8 => (node c (node (node c d) (node d c)))
  | 9 => (node (node c d) c)
  | 10 => (node (node (node c d) (node d c)) c)
  | 11 => (node (node c (node d c)) (node (node c d) c))
  | 12 => (node (node c (node (node c d) c)) (node (node c d) c))
  | 13 => (node (node c (node d c)) (node (node c (node d c)) c))
  | 14 => (node (node c (node (node c d) c)) (node (node c (node d c)) c))
  | 15 => (node c (node (node c d) c))
  | 16 => (node c (node (node (node c d) (node d c)) c))
  | 17 => (node (node c (node d c)) c)
  | _ => (node (node c (node (node c d) (node d c))) c)
private def pa (u : Column) : Context :=
  match u.val with
  | 0 => [.left (node c d)]
  | _ => [.left (node c (node (node c d) c)), .left c]
private def ap (u : Column) : Context :=
  match u.val with
  | 0 => [.right (node d c)]
  | _ => [.right (node (node c (node d c)) c), .right c]
private def aa (u : Column) : Context :=
  match u.val with
  | 0 => [.left (node c d), .right c]
  | 1 => [.left (node c (node (node c d) c)), .right c, .left c]
  | 2 => [.right c, .left c]
  | 3 => [.left c, .right c]
  | 4 => [.right c, .left (node c d), .right c]
  | 5 => [.left c, .left (node c d), .right c]
  | 6 => [.right c, .left c, .left (node c d), .right c]
  | _ => [.left c, .right c, .left (node c d), .right c]
def probe (m : Marks) (u : Column) : Context :=
  match m with
  | (false,false) => []
  | (false,true) => pa u
  | (true,false) => ap u
  | (true,true) => aa u
def rim (i : Q) : Marks := (l i,r i)
def test (i : Q) (u : Column) := fill (probe (rim i) u) (sample i)
def useCol (i : Q) (u : Column) := decide (u.val < if i.val = 0 then 1 else if i.val < 6 then 2 else 8)
def amount (i : Q) (u : Column) : Nat :=
  match i.val with
  | 0 => [0][u.val]?.getD 0
  | 1 => [1, 4][u.val]?.getD 0
  | 2 => [3, 7][u.val]?.getD 0
  | 3 => [1, 4][u.val]?.getD 0
  | 4 => [2, 6][u.val]?.getD 0
  | 5 => [2, 5, 0, 0, 2, 2, 2, 2][u.val]?.getD 0
  | 6 => [5, 10, 4, 4, 7, 7, 9, 9][u.val]?.getD 0
  | 7 => [4, 9, 3, 3, 5, 6, 7, 7][u.val]?.getD 0
  | 8 => [7, 11, 5, 6, 8, 9, 10, 10][u.val]?.getD 0
  | 9 => [4, 8, 3, 3, 6, 5, 7, 7][u.val]?.getD 0
  | 10 => [7, 11, 6, 5, 9, 8, 10, 10][u.val]?.getD 0
  | 11 => [8, 12, 7, 7, 9, 9, 11, 11][u.val]?.getD 0
  | 12 => [10, 14, 8, 9, 11, 11, 13, 13][u.val]?.getD 0
  | 13 => [10, 14, 9, 8, 11, 11, 13, 13][u.val]?.getD 0
  | 14 => [12, 16, 10, 10, 13, 13, 15, 15][u.val]?.getD 0
  | 15 => [6, 10, 4, 5, 7, 7, 8, 9][u.val]?.getD 0
  | 16 => [9, 13, 7, 7, 10, 10, 11, 12][u.val]?.getD 0
  | 17 => [6, 10, 5, 4, 7, 7, 9, 8][u.val]?.getD 0
  | _ => [9, 13, 7, 7, 10, 10, 12, 11][u.val]?.getD 0
end Rotation
