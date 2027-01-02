import InfiniteBurnside.Even.Final
import InfiniteBurnside.Even.Six

namespace EB

theorem six_closure {n : ℕ} (d : 8 ∣ n) (p : 0 < n) : SixForStructures n := by
  intro G _ B K fin t w m
  have h := sixConj d p G B t w ⟨K, fin, m⟩
  have e : Window.Third t w := by
    simpa only [Window.Third, Window.entry, zpow_ofNat, zpow_one, pow_one] using h
  exact e.closes m

theorem infinite_even {n : ℕ} (hn : 239 < n) (d : 8 ∣ n) :
    Infinite (EOdd.Burnside n) :=
  by_six hn (by omega) (six_closure d (by omega))

theorem words240 : Infinite (EOdd.Burnside 240) :=
  infinite_even (by decide) (by decide)

end EB
