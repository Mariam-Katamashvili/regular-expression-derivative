From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.

From regexderiv Require Import Alphabet.
From regexderiv Require Import Languages.
From regexderiv Require Import RegexSemantics.
From regexderiv Require Import Nullable.
From regexderiv Require Import Derivatives.
From regexderiv Require Import Canonicalization.
From regexderiv Require Import CanonicalizationCorrectness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Module Automata (X : OSYM).
  Import X.

  Module Export CC := CanonicalizationCorrectness X.

  (*
    ------------------------------------------------------------
      M = <Q, Sigma, delta, q0, F>
    ------------------------------------------------------------
  *)
  Record dfa := {
    Q     : Type;
    q0    : Q;
    delta : Q -> A -> Q;
    F     : Q -> bool
  }.

  Arguments q0 : clear implicits.
  Arguments delta : clear implicits.
  Arguments F : clear implicits.

  (*
    Extension of delta to words.
  *)
  Fixpoint delta_star (M : dfa) (q : Q M) (w : word) : Q M :=
    if w is a :: w' then @delta_star M (@delta M q a) w' else q.

  Arguments delta_star : clear implicits.

  Definition accepts (M : dfa) (w : word) : bool :=
    F M (delta_star M (q0 M) w).

  Definition dfa_lang (M : dfa) : language :=
    fun w => accepts M w.


  Definition constructed_dfa (r : regex) : dfa :=
    {| Q     := regex;
       q0    := canonize r;
       delta := fun q a => canonize (D_char a q);
       F     := has_eps |}.

  (*
    After reading u, the reached state accepts exactly the suffixes v
    such that the original regex q accepts u ++ v.
  *)
  Lemma delta_star_constructed_lang (r q : regex) (u v : word) :
    (v \in delta_star (constructed_dfa r) q u) =
    ((u ++ v) \in q).
  Proof.
    elim: u q v => [|a u IH] q v //=.
    rewrite IH.
    rewrite canonize_correct.
    exact: D_char_correct.
  Qed.

  (*
    After reading u from the start state, the reached DFA state denotes
    the same language as the derivative D u r.
  *)
  Theorem delta_star_constructed_derivative_equiv (r : regex) (u : word) :
    delta_star (constructed_dfa r) (q0 (constructed_dfa r)) u ≈ D u r.
  Proof.
    move=> v.
    rewrite (delta_star_constructed_lang r (canonize r) u v).
    rewrite canonize_correct.
    exact: (esym (D_correct u r v)).
  Qed.

  (*
      L(M) = L(r)
  *)
  Theorem dfa_correctness (r : regex) :
    dfa_lang (constructed_dfa r) ≡ den r.
  Proof.
    move=> u.
    change (has_eps (delta_star (constructed_dfa r) (q0 (constructed_dfa r)) u) =
            (u \in r)).
    rewrite nullable_correct.
    rewrite (delta_star_constructed_lang r (canonize r) u [::]).
    rewrite cats0.
    exact: canonize_correct.
  Qed.


End Automata.
