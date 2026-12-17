; benchmark generated from python API
(set-info :status unknown)
(declare-fun y () Real)
(assert
 (let ((?x23 (* 4.0 y)))
 (>= ?x23 1.0)))
(assert
 (<= (* 8.0 y) 5.0))
(assert
 (<= (* (* 2.0 (- 1.0 y)) (+ (* 4.0 y) 7.0)) (* 3.0 (+ (* 2.0 y) 1.0))))
(check-sat)
