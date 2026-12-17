; benchmark generated from python API
(set-info :status unknown)
(declare-fun y () Real)
(declare-fun x () Real)
(declare-fun N () Real)
(declare-fun V () Real)
(assert
 (let ((?x53 (* 5.0 y)))
 (= ?x53 3.0)))
(assert
 (> x 0.0))
(assert
 (< x 1.0))
(assert
 (let ((?x45 (* 3.0 x)))
 (let ((?x55 (- 2.0 ?x45)))
 (>= N ?x55))))
(assert
 (<= N (+ (- 2.0 (* 3.0 x)) (* x y))))
(assert
 (>= N 0.0))
(assert
 (let ((?x12 (- 1.0 y)))
 (let ((?x21 (- 1.0 x)))
 (let ((?x28 (* 2.0 ?x21)))
 (let ((?x29 (* ?x28 ?x12)))
 (<= N ?x29))))))
(assert
 (let ((?x12 (- 1.0 y)))
 (let ((?x47 (* ?x12 (+ 1.0 (* 3.0 x)))))
 (>= V ?x47))))
(assert
 (let ((?x12 (- 1.0 y)))
 (let ((?x44 (+ ?x12 (* (- 3.0 (* 2.0 y)) x))))
 (<= V ?x44))))
(assert
 (<= (- (* (* 2.0 (- 1.0 x)) V) N) (* (* 4.0 (- V 1.0)) N)))
(check-sat)
