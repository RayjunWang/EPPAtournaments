import Definitions.Def_TournamentEPPA_Basics
import Mathlib.Data.Finite.Defs
import EPPATournaments.Solution

/-! # Extending partial automorphisms of finite tournaments -/

namespace TournamentEPPA

/-- A single finite induced extension realizes every partial automorphism of the input tournament. -/
theorem finite_tournament_eppa {A : Type} [Finite A] (r : A → A → Prop)
    (hr : IsTournament r) :
    ∃ (B : Type) (_ : Finite B) (s : B → B → Prop) (e : A ↪ B),
      IsTournament s ∧ (∀ x y, s (e x) (e y) ↔ r x y) ∧ ExtendsAll r s e := by
  exact solution r hr

end TournamentEPPA
