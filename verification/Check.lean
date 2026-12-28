import EPPATournaments

/-! Check the public theorem independently of the abbreviations in the statement. -/

#print axioms TournamentEPPA.finite_tournament_eppa

/-- This test expands the tournament axioms and the quantifiers over partial maps. -/
example {A : Type} [Finite A] (r : A → A → Prop)
    (h₀ : ∀ a, ¬ r a a) (h₁ : ∀ a b, a ≠ b → (r a b ↔ ¬ r b a)) :
    ∃ (B : Type) (_ : Finite B) (s : B → B → Prop) (e : A ↪ B),
      ((∀ b, ¬ s b b) ∧ ∀ a b, a ≠ b → (s a b ↔ ¬ s b a)) ∧
      (∀ a b, s (e a) (e b) ↔ r a b) ∧
      ∀ (D : Set A) (p : D ↪ A),
        (∀ x y : D, r x.val y.val ↔ r (p x) (p y)) →
        ∃ g : Equiv.Perm B, (∀ x y, s (g x) (g y) ↔ s x y) ∧
          ∀ x : D, g (e x.val) = e (p x) := by
  exact TournamentEPPA.finite_tournament_eppa r ⟨h₀, h₁⟩

/--
info: 'TournamentEPPA.finite_tournament_eppa' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentEPPA.finite_tournament_eppa
