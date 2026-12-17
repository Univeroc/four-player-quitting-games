; benchmark generated from python API
(set-info :status unknown)
(declare-fun K () Real)
(declare-fun C () Real)
(declare-fun p () Real)
(declare-fun P () Real)
(assert
 (> K 1.0))
(assert
 (> C 0.0))
(assert
 (> p 0.0))
(assert
 (let ((?x26 (* C p)))
 (<= ?x26 (- K 1.0))))
(assert
 (>= P p))
(assert
 (< (* K P) (* p (+ 1.0 (* C P)))))
(check-sat)
