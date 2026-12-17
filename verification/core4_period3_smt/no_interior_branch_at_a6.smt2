; benchmark generated from python API
(set-info :status unknown)
(declare-fun a () Real)
(declare-fun x () Real)
(declare-fun y () Real)
(declare-fun N () Real)
(declare-fun V () Real)
(assert
 (= a 6.0))
(assert
 (> x 0.0))
(assert
 (< x 1.0))
(assert
 (> y 0.0))
(assert
 (< y 1.0))
(assert
 (let ((?x45 (* 3.0 x)))
 (let ((?x55 (- 2.0 ?x45)))
 (= N ?x55))))
(assert
 (let ((?x12 (- 1.0 y)))
 (let ((?x47 (* ?x12 (+ 1.0 (* 3.0 x)))))
 (= V ?x47))))
(assert
 (> N 0.0))
(assert
 (let ((?x12 (- 1.0 y)))
 (let ((?x21 (- 1.0 x)))
 (let ((?x28 (* 2.0 ?x21)))
 (let ((?x29 (* ?x28 ?x12)))
 (< N ?x29))))))
(assert
 (> V 1.0))
(assert
 (let ((?x262 (+ 1.0 (* (- a 1.0) y))))
 (= (* ?x262 (- (* (* 2.0 (- 1.0 x)) V) N)) (* (* 4.0 (- V 1.0)) N))))
(assert
 (let ((?x16 (- (* (* 2.0 (- 1.0 y)) V) N)))
 (let ((?x12 (- 1.0 y)))
 (let ((?x19 (* (* 8.0 x) ?x12)))
 (let ((?x20 (* ?x19 V)))
 (let ((?x23 (- ?x20 (* (- 1.0 x) ?x16))))
 (= ?x23 (* (* (+ (/ 59.0 17.0) (/ 1.0 1000.0)) x) ?x16))))))))
(assert
 (let ((?x16 (- (* (* 2.0 (- 1.0 y)) V) N)))
(let ((?x32 (+ (* (* 17.0 N) (- (* (* 8.0 x) (- 1.0 y)) ?x16)) (* (- (* (* 2.0 (- 1.0 x)) (- 1.0 y)) N) ?x16))))
(>= ?x32 0.0))))
(check-sat)
