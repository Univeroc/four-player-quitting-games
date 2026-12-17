; benchmark generated from python API
(set-info :status unknown)
(declare-fun y () Real)
(declare-fun a () Real)
(declare-fun b () Real)
(declare-fun V () Real)
(declare-fun z () Real)
(assert
 (let ((?x24 (* 8.0 y)))
 (>= ?x24 3.0)))
(assert
 (let ((?x24 (* 8.0 y)))
 (<= ?x24 5.0)))
(assert
 (let ((?x38 (* 100.0 a)))
 (>= ?x38 298.0)))
(assert
 (let ((?x38 (* 100.0 a)))
 (<= ?x38 302.0)))
(assert
 (let ((?x167 (* 100.0 b)))
 (>= ?x167 393.0)))
(assert
 (let ((?x167 (* 100.0 b)))
 (<= ?x167 407.0)))
(assert
 (>= (* 220.0 V) 177.0))
(assert
 (<= (* 52.0 V) 61.0))
(assert
 (= (* (- a V) z) (- (* b y) V)))
(assert
 (or (< (* 5.0 z) (* 2.0 y)) (> (* 100.0 z) 81.0) (> (* 20.0 z) (- (* 38.0 y) 7.0)) (and (= (* 8.0 y) 3.0) (> (* 1000.0 z) 335.0)) (and (= (* 8.0 y) 5.0) (< (* 1000.0 z) 694.0))))
(check-sat)
