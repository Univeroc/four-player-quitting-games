; benchmark generated from python API
(set-info :status unknown)
(declare-fun h () Real)
(declare-fun m () Real)
(declare-fun b () Real)
(declare-fun C () Real)
(declare-fun Q () Real)
(assert
 (>= h 0.0))
(assert
 (<= h 1.0))
(assert
 (>= b m))
(assert
 (or (>= Q m) (>= C (* h m))))
(assert
 (let ((?x79 (+ C (* (- 1.0 h) b))))
(let ((?x191 (ite (> Q ?x79) Q ?x79)))
(< ?x191 m))))
(check-sat)
