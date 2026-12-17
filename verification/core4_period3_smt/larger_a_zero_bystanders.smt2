; benchmark generated from python API
(set-info :status unknown)
(declare-fun x () Real)
(declare-fun y () Real)
(declare-fun a () Real)
(declare-fun N () Real)
(declare-fun V () Real)
(assert
 (> x 0.0))
(assert
 (> y 0.0))
(assert
 (< (* (+ (* 3.0 a) 13.0) y) 7.0))
(assert
 (let ((?x40 (* 2.0 y)))
 (> (* x (+ 1.0 ?x40)) ?x40)))
(assert
 (let ((?x45 (* 3.0 x)))
 (< ?x45 2.0)))
(assert
 (> a 1.0))
(assert
 (<= (* 68.0 a) 395.0))
(assert
 (let ((?x45 (* 3.0 x)))
 (let ((?x55 (- 2.0 ?x45)))
 (= N ?x55))))
(assert
 (let ((?x12 (- 1.0 y)))
 (let ((?x47 (* ?x12 (+ 1.0 (* 3.0 x)))))
 (= V ?x47))))
(assert
 (let ((?x262 (+ 1.0 (* (- a 1.0) y))))
 (= (* ?x262 (- (* (* 2.0 (- 1.0 x)) V) N)) (* (* 4.0 (- V 1.0)) N))))
(assert
 (let ((?x16 (- (* (* 2.0 (- 1.0 y)) V) N)))
(let ((?x32 (+ (* (* 17.0 N) (- (* (* 8.0 x) (- 1.0 y)) ?x16)) (* (- (* (* 2.0 (- 1.0 x)) (- 1.0 y)) N) ?x16))))
(<= ?x32 0.0))))
(check-sat)
