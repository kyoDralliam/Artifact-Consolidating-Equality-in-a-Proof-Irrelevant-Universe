From elpi Require Import elpi.

Elpi Command deepind.

Elpi Accumulate lp:{{
  pred do-type term, term, list term, term, term -> term.
  do-type (prod N T X) P L I IP (prod N T x\prod NP {{lp:P lp:J lp:x}} _\prod NPrec {{lp:IP lp:J lp:x}} _\(Y x)) :-
    coq.unify-eq T {{lp:I lp:J}} ok,
    !,
    coq.name-suffix N "P" NP,
    coq.name-suffix N "Prec" NPrec,
    @pi-decl N T x\
      do-type (X x) P (x :: L) I IP (Y x).
  % Deal with recursive arguments behind a single arrow
  do-type (prod N T X) P L I IP (prod N T x\prod NP (prod Np Param p\{{lp:P lp:J (lp:x lp:p)}}) _\prod NPrec (prod Np Param p\{{lp:IP lp:J (lp:x lp:p)}}) _\(Y x)) :-
    coq.unify-eq T {{lp:Param -> lp:I lp:J}} ok,
    !,
    coq.name-suffix N "p" Np,
    coq.name-suffix N "P" NP,
    coq.name-suffix N "Prec" NPrec,
    @pi-decl N T x\
      do-type (X x) P (x :: L) I IP (Y x).
  do-type (prod N T X) P L I IP (prod N T Y) :-
    @pi-decl N T x\
      do-type (X x) P (x :: L) I IP (Y x).
  do-type X _ L I IP R' :- !,
    coq.unify-eq X {{lp:I lp:J}} ok,
    std.rev L (Hd::Args),
    (coq.mk-app Hd Args R),
    R' = {{lp:IP lp:J lp:R}}.

  pred do-constructor indc-decl, term, term, term -> indc-decl.
  do-constructor (constructor C A) P I IP (constructor NewC (arity B)) :- !,
    coq.locate C G,
    NewC is C ^ "P",
    coq.arity->term A T,
    do-type T P [global G] I IP B.

  pred make-predicate term, term -> term.
  make-predicate (prod N T X) G (prod N T x\Y x) :-
    @pi-decl N T x\
      make-predicate (X x) {{lp:G lp:x}} (Y x).
  make-predicate _ G (prod `u` G _\{{Type}}) :- !.

  pred do-ind gref ->.
  do-ind (indt I) :- !,
    coq.env.indt-decl I (inductive Id tt Ty Cons),
    PTy = {make-predicate {coq.arity->term Ty} (global (indt I))},
    @pi-decl `P` PTy P\
      @pi-decl `IP` PTy IP\
        (std.map (Cons (global (indt I))) (C\ R\ do-constructor C P (global (indt I)) IP R) (Cons' P IP)),
    IdP is (Id ^ "P"),
    coq.env.add-indt (parameter "P" explicit PTy P\(inductive IdP tt (arity PTy) (Cons' P))) _.

  main [str I] :- do-ind {coq.locate I}.
  main _ :- coq.error "Give an inductive!!!!!!".
}}.
