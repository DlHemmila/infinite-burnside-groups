import InfiniteBurnside.Odd.Frame.Burnside.Basis.ThueMorse
import InfiniteBurnside.Odd.Frame.Burnside.Clock.Trace

set_option autoImplicit false

/-!
# Matching trees

`Match T T' sh`: the lines and destinations of two trees correspond, with every coordinate of `T'`
smaller by `sh`. This is used for the translations of the group.
-/

namespace Clock

variable {N Z N' Z' : Type}

structure Match (T : Tree N Z) (T' : Tree N' Z') (sh : Int) where
  rel : N → N' → Prop
  relZ : Z → Z' → Prop
  d : T'.d = T.d
  agree : ∀ {z z' w w'}, relZ z z' → relZ w w' → ∀ c, T'.agree z' w' c ↔ T.agree z w (c + sh)
  e : ∀ {n n'}, rel n n' → relZ (T.e n) (T'.e n')
  rev : ∀ {n n'}, rel n n' → rel (T.rev n) (T'.rev n')
  p : ∀ {n n'}, rel n n' → T'.p n' = T.p n
  a : ∀ {n n'}, rel n n' → T'.a n' = T.a n - sh
  D : ∀ {z z'}, relZ z z' → T'.D z' = T.D z - sh
  left : ∀ n, ∃ n', rel n n'
  right : ∀ n', ∃ n, rel n n'

namespace Match

variable {T : Tree N Z} {T' : Tree N' Z'} {sh : Int} (F : Match T T' sh)

include F

theorem cut {n : N} {n' : N'} (h : F.rel n n') (k : Int) : T'.cut n' k = T.cut n k - sh := by
  unfold Tree.cut
  rw [F.a h, F.p h]
  omega

theorem agree' {z : Z} {z' : Z'} {w : Z} {w' : Z'} (h : F.relZ z z') (h' : F.relZ w w') (c : Int) :
    T'.agree z' w' (c - sh) ↔ T.agree z w c := by
  have := F.agree h h' (c - sh)
  have e : c - sh + sh = c := by omega
  rw [e] at this
  exact this

theorem b {n : N} {n' : N'} (h : F.rel n n') : T'.b n' = T.b n - sh := by
  have h1 := F.agree' (F.e h) (F.e (F.rev h))
  have a1 := (T'.birth n' _).mp ((h1 _).mpr ((T.birth n _).mpr (Int.le_refl _)))
  have a2 := (T'.birth n' _).mpr (Int.le_refl _)
  have a3 := (T.birth n _).mp ((F.agree (F.e h) (F.e (F.rev h)) _).mp a2)
  omega

variable {φ φ' : Int → Int}

end Match

end Clock
