; benchmark generated from python API
(set-info :status unknown)
(declare-fun y () Real)
(declare-fun d () Real)
(declare-fun e () Real)
(declare-fun h () Real)
(declare-fun x () Real)
(assert
 (let ((?x24 (* 8.0 y)))
 (>= ?x24 3.0)))
(assert
 (let ((?x24 (* 8.0 y)))
 (<= ?x24 5.0)))
(assert
 (let ((?x107 (* 100.0 d)))
 (>= ?x107 98.0)))
(assert
 (let ((?x107 (* 100.0 d)))
 (<= ?x107 102.0)))
(assert
 (let ((?x117 (* 100.0 e)))
 (>= ?x117 198.0)))
(assert
 (let ((?x117 (* 100.0 e)))
 (<= ?x117 202.0)))
(assert
 (let ((?x26 (* 10.0 h)))
 (>= ?x26 (- 1.0))))
(assert
 (let ((?x26 (* 10.0 h)))
 (<= ?x26 1.0)))
(assert
 (= (* x (- d (* h y))) (* e y)))
(assert
 (or (< (* 100.0 x) (* 182.0 y)) (> (* 100.0 x) (* 221.0 y))))
(check-sat)
