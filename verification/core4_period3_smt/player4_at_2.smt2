; benchmark generated from python API
(set-info :status unknown)
(declare-fun x () Real)
(declare-fun y () Real)
(declare-fun N () Real)
(declare-fun V () Real)
(assert
 (> x 0.0))
(assert
 (< x 1.0))
(assert
 (> y 0.0))
(assert
 (let ((?x53 (* 5.0 y)))
 (< ?x53 3.0)))
(assert
 (let ((?x45 (* 3.0 x)))
 (let ((?x55 (- 2.0 ?x45)))
 (>= N ?x55))))
(assert
 (<= N (+ (- 2.0 (* 3.0 x)) (* x y))))
(assert
 (> N 0.0))
(assert
 (let ((?x12 (- 1.0 y)))
 (let ((?x29 (* (* 2.0 (- 1.0 x)) ?x12)))
 (< N ?x29))))
(assert
 (> V 1.0))
(assert
 (let ((?x12 (- 1.0 y)))
 (let ((?x47 (* ?x12 (+ 1.0 (* 3.0 x)))))
 (>= V ?x47))))
(assert
 (let ((?x12 (- 1.0 y)))
 (let ((?x44 (+ ?x12 (* (- 3.0 (* 2.0 y)) x))))
 (<= V ?x44))))
(assert
 (let ((?x12 (- 1.0 y)))
 (let ((?x19 (* (* 8.0 x) ?x12)))
 (let ((?x20 (* ?x19 V)))
 (let ((?x23 (- ?x20 (* (- 1.0 x) (- (* (* 2.0 ?x12) V) N)))))
 (> (* 17.0 ?x23) (* (* 59.0 x) (- (* (* 2.0 ?x12) V) N))))))))
(assert
 (let ((?x16 (- (* (* 2.0 (- 1.0 y)) V) N)))
(let ((?x39 (- (* 17.0 (- (* (* (* 8.0 x) (- 1.0 y)) V) ?x16)) (* (* 14.0 (- V 1.0)) ?x16))))
(<= ?x39 0.0))))
(check-sat)
