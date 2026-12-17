; benchmark generated from python API
(set-info :status unknown)
(declare-fun y () Real)
(declare-fun h () Real)
(declare-fun x () Real)
(assert
 (let ((?x24 (* 8.0 y)))
 (>= ?x24 3.0)))
(assert
 (let ((?x24 (* 8.0 y)))
 (<= ?x24 5.0)))
(assert
 (let ((?x160 (* 10.0 h)))
 (>= ?x160 (- 1.0))))
(assert
 (let ((?x160 (* 10.0 h)))
 (<= ?x160 1.0)))
(assert
 (let ((?x72 (* 2.0 y)))
 (= (* x (- 1.0 (* h y))) ?x72)))
(assert
 (or (< (* 17.0 x) (* 32.0 y)) (> (* 15.0 x) (* 32.0 y))))
(check-sat)
