; benchmark generated from python API
(set-info :status unknown)
(declare-fun h () Real)
(declare-fun b () Real)
(declare-fun C () Real)
(declare-fun Q () Real)
(assert
 (> h 0.0))
(assert
 (<= h 1.0))
(assert
 (let ((?x79 (+ C (* (- 1.0 h) b))))
 (let ((?x191 (ite (> Q ?x79) Q ?x79)))
 (> b ?x191))))
(assert
 (let ((?x79 (+ C (* (- 1.0 h) b))))
(let ((?x191 (ite (> Q ?x79) Q ?x79)))
(or (> Q ?x191) (> C (* h ?x191))))))
(check-sat)
