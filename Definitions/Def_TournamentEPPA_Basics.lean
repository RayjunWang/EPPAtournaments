import Mathlib.Data.Set.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Embedding.Basic

namespace TournamentEPPA

def IsTournament {A : Type} (r : A → A → Prop) : Prop :=
  (∀ a, ¬ r a a) ∧ ∀ a b, a ≠ b → (r a b ↔ ¬ r b a)

def ExtendsAll {A B : Type} (r : A → A → Prop) (s : B → B → Prop) (e : A ↪ B) : Prop :=
  ∀ (D : Set A) (p : D ↪ A),
    (∀ x y : D, r x.val y.val ↔ r (p x) (p y)) →
    ∃ g : Equiv.Perm B, (∀ x y, s (g x) (g y) ↔ s x y) ∧
      ∀ x : D, g (e x.val) = e (p x)

end TournamentEPPA
