(* Finitely many derivatives: Theorem 4.1(5), and the part of Theorem 4.1(4)
   that does not depend on the choice of the similarity.

   Proof structure adapted from Coquand & Siles, CPP 2011,
   rocq-community/regexp-Brzozowski, finite_der.v, MIT licence.

   Taken from their development: the specification of the similarity (an
   equivalence that is a congruence and makes + idempotent, commutative and
   associative), and the decomposition of the derivatives of a product and of a
   star into sums. Each lemma below names its counterpart there.

   Different here:
   - finiteness is a covering list (D_reprs) instead of their inductively
     finite sets, so the counting part of the argument is new;
   - the specification has three more laws (r + ∅ ~ r, ε·r ~ r, ∅·r ~ ∅),
     because our derivative of a product is D_a(r)·s + ν(r)·D_a(s), while
     theirs branches on nullability and never builds ε·_ or ∅·_. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.

From regexderiv Require Import Alphabet.
From regexderiv Require Import Languages.
From regexderiv Require Import RegexSemantics.
From regexderiv Require Import Nullable.
From regexderiv Require Import Derivatives.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Module DerivativeFiniteness (X : SYM).
  Import X.

  Module Export D := Derivatives X.

  (* All sublists of a list. *)
  Fixpoint sublists (T : Type) (l : seq T) : seq (seq T) :=
    if l is x :: l' then
      let s := sublists l' in [seq x :: m | m <- s] ++ s
    else [:: [::]].

  Lemma filter_sublists (T : eqType) (p : pred T) (l : seq T) :
    filter p l \in sublists l.
  Proof.
    elim: l => [|x l IH] //=.
    rewrite mem_cat; case: (p x); last by rewrite IH orbT.
    by rewrite map_f.
  Qed.

  (* Representatives of the derivatives of r: for every similarity that meets
     the specification below, each D_u(r) is similar to one of them
     (D_reprs_complete). The list does not depend on the similarity.
     - D_u(r1·r2) is a sum of D_u(r1)·r2 and of derivatives of r2;
     - D_u(r1* ), for a non-empty u, is a sum of expressions D_w(r1)·r1*. *)
  Fixpoint D_reprs (r : regex) : seq regex :=
    match r with
    | Empty     => [:: Empty]
    | Eps       => [:: Eps; Empty]
    | Char a    => [:: Char a; Eps; Empty]
    | Alt r1 r2 => [seq Alt x y | x <- D_reprs r1, y <- D_reprs r2]
    | And r1 r2 => [seq And x y | x <- D_reprs r1, y <- D_reprs r2]
    | Neg r1    => [seq Neg x | x <- D_reprs r1]
    | Seq r1 r2 => [seq mkPlus_list (Seq x r2 :: m)
                      | x <- D_reprs r1, m <- sublists (D_reprs r2)]
    | Star r1   => Star r1 ::
                   [seq mkPlus_list [seq Seq y (Star r1) | y <- m]
                      | m <- sublists (D_reprs r1)]
    end.

  Section AbstractSimilarity.

    (* Specification of the similarity. Coquand-Siles: the Section variables of
       finite_der.v. sim_Alt0, sim_Seq1 and sim_Seq0 are the three extra laws.
       Congruence for Seq is needed in the left argument only, and congruence
       for Star is not needed. *)
    Variable sim : regex -> regex -> Prop.
    Hypothesis sim_refl : forall r, sim r r.
    Hypothesis sim_sym : forall r s, sim r s -> sim s r.
    Hypothesis sim_trans : forall r s t, sim r s -> sim s t -> sim r t.
    Hypothesis sim_AltI : forall r, sim (Alt r r) r.
    Hypothesis sim_AltC : forall r s, sim (Alt r s) (Alt s r).
    Hypothesis sim_AltA : forall r s t, sim (Alt (Alt r s) t) (Alt r (Alt s t)).
    Hypothesis sim_Alt0 : forall r, sim (Alt r Empty) r.
    Hypothesis sim_Seq1 : forall r, sim (Seq Eps r) r.
    Hypothesis sim_Seq0 : forall r, sim (Seq Empty r) Empty.
    Hypothesis sim_Alt : forall r r' s s',
      sim r r' -> sim s s' -> sim (Alt r s) (Alt r' s').
    Hypothesis sim_SeqL : forall r r' s, sim r r' -> sim (Seq r s) (Seq r' s).
    Hypothesis sim_And : forall r r' s s',
      sim r r' -> sim s s' -> sim (And r s) (And r' s').
    Hypothesis sim_Neg : forall r r', sim r r' -> sim (Neg r) (Neg r').

    Lemma sim_0Alt (r : regex) : sim (Alt Empty r) r.
    Proof. exact: sim_trans (sim_AltC _ _) (sim_Alt0 _). Qed.

    (* The two summands that ν contributes to a derivative of a product.
       No Coquand-Siles counterpart: their der has no ν. *)
    Lemma D_Seq_Empty (u : word) (s : regex) : sim (D u (Seq Empty s)) Empty.
    Proof.
      elim: u s => [|a u IH] s /=; first exact: sim_Seq0.
      rewrite /nu /= D_Alt.
      exact: sim_trans (sim_Alt (IH _) (IH _)) (sim_AltI _).
    Qed.

    Lemma D_Seq_Eps (u : word) (s : regex) : sim (D u (Seq Eps s)) (D u s).
    Proof.
      elim: u s => [|a u IH] s /=; first exact: sim_Seq1.
      rewrite /nu /= D_Alt.
      exact: sim_trans (sim_Alt (D_Seq_Empty _ _) (IH _)) (sim_0Alt _).
    Qed.

    (* Sums of lists. Coquand-Siles: rPlus, rPlus_congr, rPlus2_cat. *)
    Lemma sum_cons (x : regex) (l : seq regex) :
      sim (mkPlus_list (x :: l)) (Alt x (mkPlus_list l)).
    Proof.
      by case: l => [|y l] /=; [apply: sim_sym; exact: sim_Alt0 | exact: sim_refl].
    Qed.

    (* Inclusion of expressions, r + s ~ s. Coquand-Siles: reg_incl, with
       reg_incl_Plus, reg_incl_Pl, reg_incl_Pr, reg_incl_sim. *)
    Definition incl (r s : regex) : Prop := sim (Alt r s) s.

    Lemma incl_trans (r s t : regex) : incl r s -> incl s t -> incl r t.
    Proof.
      rewrite /incl => Hrs Hst.
      apply: sim_trans (sim_Alt (sim_refl r) (sim_sym Hst)) _.
      apply: sim_trans (sim_sym (sim_AltA _ _ _)) _.
      exact: sim_trans (sim_Alt Hrs (sim_refl t)) Hst.
    Qed.

    Lemma sim_incl (r s : regex) : sim r s -> incl r s.
    Proof. move=> H; exact: sim_trans (sim_Alt H (sim_refl s)) (sim_AltI s). Qed.

    Lemma incl_antisym (r s : regex) : incl r s -> incl s r -> sim r s.
    Proof.
      rewrite /incl => Hrs Hsr.
      exact: sim_trans (sim_sym Hsr) (sim_trans (sim_AltC _ _) Hrs).
    Qed.

    Lemma incl_Altl (r s : regex) : incl r (Alt r s).
    Proof.
      rewrite /incl.
      exact: sim_trans (sim_sym (sim_AltA _ _ _))
                       (sim_Alt (sim_AltI r) (sim_refl s)).
    Qed.

    Lemma incl_Altr (r s : regex) : incl s (Alt r s).
    Proof. exact: incl_trans (incl_Altl s r) (sim_incl (sim_AltC s r)). Qed.

    Lemma Alt_incl (r s t : regex) : incl r t -> incl s t -> incl (Alt r s) t.
    Proof.
      rewrite /incl => Hr Hs.
      apply: sim_trans (sim_AltA _ _ _) _.
      exact: sim_trans (sim_Alt (sim_refl r) Hs) Hr.
    Qed.

    (* Coquand-Siles: lreg_incl1, reg_incl_has. *)
    Lemma mem_incl_sum (x : regex) (l : seq regex) :
      x \in l -> incl x (mkPlus_list l).
    Proof.
      elim: l => [|y l IH] //.
      rewrite in_cons => /orP [/eqP ->|/IH H];
        apply: incl_trans (sim_incl (sim_sym (sum_cons y l))).
      - exact: incl_Altl.
      - exact: incl_trans H (incl_Altr _ _).
    Qed.

    (* Coquand-Siles: lreg_incl_reg. *)
    Lemma sum_incl (l : seq regex) (t : regex) :
      (forall x, x \in l -> incl x t) -> incl (mkPlus_list l) t.
    Proof.
      elim: l => [|y l IH] H; first exact: sim_0Alt.
      apply: incl_trans (sim_incl (sum_cons y l)) _.
      apply: Alt_incl; first by apply: H; rewrite mem_head.
      by apply: IH => x Hx; apply: H; rewrite in_cons Hx orbT.
    Qed.

    (* A sum depends only on the set of its summands, up to similarity.
       Coquand-Siles: fConc2_compat, fStar_compat, lreg_incl_eqs. *)
    Lemma sum_set (l l' : seq regex) :
      (forall x, x \in l -> exists2 y, y \in l' & sim x y) ->
      (forall y, y \in l' -> exists2 x, x \in l & sim y x) ->
      sim (mkPlus_list l) (mkPlus_list l').
    Proof.
      move=> H1 H2; apply: incl_antisym; apply: sum_incl => x Hx.
      - have [y Hy Hxy] := H1 x Hx.
        exact: incl_trans (sim_incl Hxy) (mem_incl_sum Hy).
      - have [y Hy Hxy] := H2 x Hx.
        exact: incl_trans (sim_incl Hxy) (mem_incl_sum Hy).
    Qed.

    Lemma sum_cat (l1 l2 : seq regex) :
      sim (mkPlus_list (l1 ++ l2)) (Alt (mkPlus_list l1) (mkPlus_list l2)).
    Proof.
      elim: l1 => [|x l1 IH]; first exact: sim_sym (sim_0Alt _).
      rewrite cat_cons.
      apply: sim_trans (sum_cons x (l1 ++ l2)) _.
      apply: sim_trans (sim_Alt (sim_refl x) IH) _.
      apply: sim_trans (sim_sym (sim_AltA _ _ _)) _.
      exact: sim_Alt (sim_sym (sum_cons x l1)) (sim_refl _).
    Qed.

    (* D_u(r·s) is the sum of D_u(r)·s and of derivatives of s by non-empty
       words that are no longer than u.
       Coquand-Siles: wder_sigma, wder_Conc, incl_der_pred_conc. *)
    Lemma D_Seq_shape (u : word) (r s : regex) :
      exists2 vs : seq word,
        all (fun v => (0 < size v) && (size v <= size u)) vs &
        sim (D u (Seq r s))
            (mkPlus_list (Seq (D u r) s :: [seq D v s | v <- vs])).
    Proof.
      elim: u r s => [|a t IH] r s; first by exists [::] => //=.
      have [vs Hvs Hsim] := IH (D_char a r) s.
      have Hvs' : all (fun v => (0 < size v) && (size v <= size (a :: t))) vs.
      { apply: sub_all Hvs => v /andP [-> Hv] /=; exact: leqW. }
      have -> : D (a :: t) (Seq r s) =
                Alt (D t (Seq (D_char a r) s)) (D t (Seq (nu r) (D_char a s))).
      { by rewrite /= D_Alt. }
      rewrite /nu; case E: (has_eps r).
      - (* r nullable: one more summand, D_(a t)(s) *)
        exists ((a :: t) :: vs); first by rewrite /= ltnSn Hvs'.
        apply: sim_trans (sim_Alt Hsim (D_Seq_Eps t (D_char a s))) _.
        apply: sim_trans (sim_AltC _ _) _.
        apply: sim_trans (sim_sym (sum_cons _ _)) _.
        apply: (@sum_set
                  (D t (D_char a s) :: Seq (D t (D_char a r)) s
                     :: [seq D v s | v <- vs])
                  (Seq (D t (D_char a r)) s :: D t (D_char a s)
                     :: [seq D v s | v <- vs])) => x; rewrite !inE.
        + case/orP=> [/eqP ->|/orP [/eqP ->|Hx]].
          * by exists (D t (D_char a s)); rewrite ?inE ?eqxx ?orbT.
          * by exists (Seq (D t (D_char a r)) s); rewrite ?inE ?eqxx.
          * by exists x; rewrite ?inE ?Hx ?orbT.
        + case/orP=> [/eqP ->|/orP [/eqP ->|Hx]].
          * by exists (Seq (D t (D_char a r)) s); rewrite ?inE ?eqxx ?orbT.
          * by exists (D t (D_char a s)); rewrite ?inE ?eqxx.
          * by exists x; rewrite ?inE ?Hx ?orbT.
      - (* r not nullable: the second summand is similar to ∅ *)
        exists vs => //.
        apply: sim_trans (sim_Alt Hsim (D_Seq_Empty t (D_char a s))) _.
        exact: sim_Alt0.
    Qed.

    (* A sum of sums is a sum. Coquand-Siles: rPlus2_cat. *)
    Lemma collect_sums (g h : word -> regex) (vs : seq word) :
      (forall v, v \in vs ->
         exists ws, sim (g v) (mkPlus_list [seq h w | w <- ws])) ->
      exists ws, sim (mkPlus_list [seq g v | v <- vs])
                     (mkPlus_list [seq h w | w <- ws]).
    Proof.
      elim: vs => [|v vs IH] H; first by exists [::].
      have [ws Hws] := H v (mem_head _ _).
      have [ws' Hws'] : exists ws', sim (mkPlus_list [seq g v | v <- vs])
                                        (mkPlus_list [seq h w | w <- ws']).
      { by apply: IH => v' Hv'; apply: H; rewrite in_cons Hv' orbT. }
      exists (ws ++ ws'); rewrite map_cat map_cons.
      apply: sim_trans (sum_cons _ _) _.
      exact: sim_trans (sim_Alt Hws Hws') (sim_sym (sum_cat _ _)).
    Qed.

    (* For a non-empty u, D_u(r* ) is a sum of expressions D_w(r)·r*.
       Coquand-Siles: wder_Star, incl_star_tool, incl_der_pred_star. *)
    Lemma D_Star_shape (n : nat) (u : word) (r : regex) :
      size u <= n -> u != [::] ->
      exists ws : seq word,
        sim (D u (Star r)) (mkPlus_list [seq Seq (D w r) (Star r) | w <- ws]).
    Proof.
      elim: n u => [|n IH] [|a t] //= Hn _.
      have [vs Hvs Hsim] := D_Seq_shape t (D_char a r) (Star r).
      have [ws Hws] : exists ws,
          sim (mkPlus_list [seq D v (Star r) | v <- vs])
              (mkPlus_list [seq Seq (D w r) (Star r) | w <- ws]).
      { apply: collect_sums => v Hv.
        have /andP [Hv0 Hvt] := allP Hvs v Hv.
        apply: IH; first exact: leq_trans Hvt Hn.
        by rewrite -size_eq0 -lt0n. }
      exists ((a :: t) :: ws).
      apply: sim_trans Hsim _.
      apply: sim_trans (sum_cons _ _) _.
      exact: sim_trans (sim_Alt (sim_refl _) Hws) (sim_sym (sum_cons _ _)).
    Qed.

    (* The representatives met by a finite list of words form a sublist of
       D_reprs r. This replaces the finite-set combinatorics of Coquand-Siles
       (finite_pred_der_conc, finite_pred_der_star). *)
    Lemma collect_reprs (r : regex) (us : seq word) :
      (forall u : word, exists2 x, x \in D_reprs r & sim (D u r) x) ->
      exists m, [/\ m \in sublists (D_reprs r),
                    forall u, u \in us -> exists2 y, y \in m & sim (D u r) y
                  & forall y, y \in m -> exists2 u, u \in us & sim (D u r) y].
    Proof.
      move=> H.
      have [ys [Hys1 Hys2 Hys3]] : exists ys : seq regex,
        [/\ forall y, y \in ys -> y \in D_reprs r,
            forall u, u \in us -> exists2 y, y \in ys & sim (D u r) y
          & forall y, y \in ys -> exists2 u, u \in us & sim (D u r) y].
      { elim: us => [|u us [ys [I1 I2 I3]]]; first by exists [::]; split.
        have [x Hx Hsim] := H u.
        exists (x :: ys); split.
        - by move=> y; rewrite in_cons => /orP [/eqP ->|/I1].
        - move=> u'; rewrite in_cons => /orP [/eqP ->|/I2 [y Hy Hs]].
          + by exists x; rewrite ?mem_head.
          + by exists y; rewrite ?in_cons ?Hy ?orbT.
        - move=> y; rewrite in_cons => /orP [/eqP ->|/I3 [u' Hu' Hs]].
          + by exists u; rewrite ?mem_head.
          + by exists u'; rewrite ?in_cons ?Hu' ?orbT. }
      exists (filter (mem ys) (D_reprs r)); split; first exact: filter_sublists.
      - move=> u /Hys2 [y Hy Hs]; exists y => //.
        by rewrite mem_filter /= Hy Hys1.
      - by move=> y; rewrite mem_filter => /andP [/Hys3 Hy _].
    Qed.

    (* Every derivative of r is similar to one of the representatives.
       Coquand-Siles: finite_number_of_der, with finite_der_Plus,
       finite_der_And, finite_der_Not, finite_der_Conc and finite_der_Star for
       the five inductive cases, and wder_Void, wder_Eps, wder_Atom for the
       base cases. *)
    Theorem D_reprs_complete (r : regex) (u : word) :
      exists2 x, x \in D_reprs r & sim (D u r) x.
    Proof.
      elim: r u => [| |c|r1 IH1 r2 IH2|r1 IH1 r2 IH2|r1 IH1|r1 IH1 r2 IH2|r1 IH1] u.
      - (* Empty *)
        by exists Empty; rewrite ?D_Empty ?inE.
      - (* Eps *)
        case: u => [|a t] /=; first by exists Eps; rewrite ?inE.
        by exists Empty; rewrite ?D_Empty ?inE ?orbT.
      - (* Char *)
        case: u => [|a [|b t]] /=; first by exists (Char c); rewrite ?inE ?eqxx.
        + by case: (a == c); [exists Eps | exists Empty]; rewrite ?inE ?eqxx ?orbT.
        + by exists Empty; case: (a == c); rewrite /= ?D_Empty ?inE ?orbT.
      - (* Alt *)
        have [x Hx Sx] := IH1 u; have [y Hy Sy] := IH2 u.
        exists (Alt x y); first by apply/allpairsP; exists (x, y).
        by rewrite D_Alt; apply: sim_Alt.
      - (* Seq *)
        have [vs _ Hsim] := D_Seq_shape u r1 r2.
        have [x Hx Sx] := IH1 u.
        have [m [Hm M1 M2]] := collect_reprs vs IH2.
        exists (mkPlus_list (Seq x r2 :: m));
          first by apply/allpairsP; exists (x, m).
        apply: sim_trans Hsim _; apply: sum_set => z; rewrite !inE.
        + case/orP=> [/eqP ->|/mapP [v Hv ->]].
          * by exists (Seq x r2); rewrite ?inE ?eqxx //; apply: sim_SeqL.
          * by have [y Hy Sy] := M1 v Hv; exists y; rewrite ?inE ?Hy ?orbT.
        + case/orP=> [/eqP ->|Hz].
          * exists (Seq (D u r1) r2); rewrite ?inE ?eqxx //.
            by apply: sim_SeqL; exact: sim_sym.
          * have [v Hv Sv] := M2 z Hz; exists (D v r2); last exact: sim_sym.
            by rewrite inE; apply/orP; right; apply/mapP; exists v.
      - (* Star *)
        case: u => [|a t]; first by exists (Star r1); rewrite ?mem_head.
        have [ws Hsim] := @D_Star_shape (size (a :: t)) (a :: t) r1 (leqnn _) isT.
        have [m [Hm M1 M2]] := collect_reprs ws IH1.
        exists (mkPlus_list [seq Seq y (Star r1) | y <- m]).
        { by rewrite /= in_cons; apply/orP; right; apply/mapP; exists m. }
        apply: sim_trans Hsim _; apply: sum_set => z.
        + case/mapP=> w Hw ->; have [y Hy Sy] := M1 w Hw.
          by exists (Seq y (Star r1)); [exact: map_f | exact: sim_SeqL].
        + case/mapP=> y Hy ->; have [w Hw Sw] := M2 y Hy.
          exists (Seq (D w r1) (Star r1)); first exact: map_f.
          by apply: sim_SeqL; exact: sim_sym.
      - (* And *)
        have [x Hx Sx] := IH1 u; have [y Hy Sy] := IH2 u.
        exists (And x y); first by apply/allpairsP; exists (x, y).
        by rewrite D_And; apply: sim_And.
      - (* Neg *)
        have [x Hx Sx] := IH1 u.
        exists (Neg x); first exact: map_f.
        by rewrite D_Neg; apply: sim_Neg.
    Qed.

  End AbstractSimilarity.

  (* Semantic equivalence meets the specification, so every derivative of r
     denotes the same language as one of the representatives. *)
  Lemma D_reprs_equiv (r : regex) (u : word) :
    exists2 x, x \in D_reprs r & D u r ≈ x.
  Proof.
    apply: (@D_reprs_complete re_equiv).
    - exact: re_equiv_refl.
    - exact: re_equiv_sym.
    - exact: re_equiv_trans.
    - by move=> s w; rewrite -!topredE /= /plus /Languages.plus orbb.
    - by move=> s t w; rewrite -!topredE /= /plus /Languages.plus orbC.
    - by move=> s t v w; rewrite -!topredE /= /plus /Languages.plus orbA.
    - by move=> s w; rewrite -!topredE /= /plus /Languages.plus orbF.
    - by move=> s w; rewrite -!topredE /=; exact: Languages.conc_eps_l.
    - by move=> s w; rewrite -!topredE /=; exact: Languages.conc_void_l.
    - by move=> s s' t t'; exact: re_equiv_Alt.
    - by move=> s s' t Hs; apply: re_equiv_Seq => //; exact: re_equiv_refl.
    - by move=> s s' t t'; exact: re_equiv_And.
    - exact: re_equiv_Neg.
  Qed.

  (* Theorem 4.1(5), semantic finiteness: a regular language has finitely many
     derivatives. Every ∂_u(L) is the language of an expression in one finite
     list. Coquand-Siles: build_list_der_ok (equiv.v), which is stated for the
     two-letter alphabet. *)
  Theorem dlang_finite (L : language) : regular L ->
    exists l : seq regex, forall u : word,
      exists s, List.In s l /\ dlang u L =i den s.
  Proof.
    move=> [r Hr]; exists (D_reprs r) => u.
    have [x Hx Hsim] := D_reprs_equiv r u.
    exists x; split; first by move/(In_map_mem id): Hx; rewrite map_id.
    move=> w; rewrite (@dlang_den L r u Hr w).
    exact: Hsim.
  Qed.

End DerivativeFiniteness.
