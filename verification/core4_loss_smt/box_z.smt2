; benchmark generated from python API
(set-info :status unknown)
(declare-fun y () Real)
(declare-fun A () Real)
(declare-fun V () Real)
(declare-fun z () Real)
(assert
 (let ((?x24 (* 8.0 y)))
 (>= ?x24 3.0)))
(assert
 (let ((?x24 (* 8.0 y)))
 (<= ?x24 5.0)))
(assert
 (let ((?x100 (* 20.0 A)))
 (>= ?x100 59.0)))
(assert
 (let ((?x100 (* 20.0 A)))
 (<= ?x100 61.0)))
(assert
 (>= (* 220.0 V) 177.0))
(assert
 (<= (* 52.0 V) 61.0))
(assert
 (= (* (- 3.0 V) z) (- (* (+ 1.0 A) y) V)))
(assert
 (or (< (* 20.0 z) 3.0) (> (* 5.0 z) 4.0) (> (* 3.0 z) (* 4.0 y)) (and (= (* 8.0 y) 3.0) (> (* 3.0 z) 1.0)) (and (= (* 8.0 y) 5.0) (< (* 10.0 z) 7.0))))
(check-sat)
