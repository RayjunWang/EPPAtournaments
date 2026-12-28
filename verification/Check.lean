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

#print axioms TournamentEPPA.finite_tournament_coherent_eppa

/-- A second statement, with no project-specific definitions in the type.
In particular, the equation of permutations holds on the *entire* extension. -/
example {A : Type} [Finite A] (r : A → A → Prop)
    (h₁ : ∀ a, ¬ r a a) (h₂ : ∀ a b, a ≠ b → (r a b ↔ ¬ r b a)) :
    ∃ (C : Type) (_ : Finite C) (t : C → C → Prop) (j : A ↪ C)
      (Φ : ∀ (D E : Set A) (p : D ≃ E),
        (∀ x y, r x.val y.val ↔ r (p x).val (p y).val) → Equiv.Perm C),
      (∀ a, ¬ t a a) ∧ (∀ a b, a ≠ b → (t a b ↔ ¬ t b a)) ∧
      (∀ a b, t (j a) (j b) ↔ r a b) ∧
      (∀ D E p hp x y, t (Φ D E p hp x) (Φ D E p hp y) ↔ t x y) ∧
      (∀ (D E : Set A) (p : D ≃ E) hp (x : D), Φ D E p hp (j x.val) = j (p x).val) ∧
      ∀ (D E F : Set A) (p : D ≃ E) (q : E ≃ F)
        (hp : ∀ x y, r x.val y.val ↔ r (p x).val (p y).val)
        (hq : ∀ x y, r x.val y.val ↔ r (q x).val (q y).val) (z : C),
        Φ D F (p.trans q) (fun x y => (hp x y).trans (hq (p x) (p y))) z =
          Φ E F q hq (Φ D E p hp z) := by
  obtain ⟨C,hC,t,j,φ,ht,hj,ha,he,hm⟩ :=
    TournamentEPPA.finite_tournament_coherent_eppa r ⟨h₁,h₂⟩
  exact ⟨C,hC,t,j,φ,ht.1,ht.2,hj,ha,he,hm⟩

/--
info: 'TournamentEPPA.finite_tournament_coherent_eppa' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TournamentEPPA.finite_tournament_coherent_eppa
