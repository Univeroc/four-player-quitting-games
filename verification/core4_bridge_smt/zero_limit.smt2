; benchmark generated from python API
(set-info :status unknown)
(declare-fun w () Real)
(declare-fun y () Real)
(declare-fun z () Real)
(declare-fun x () Real)
(assert
 (= (+ (+ (+ (+ 0.0 x) z) y) w) 1.0))
(assert
 (>= x 0.0))
(assert
 (>= z 0.0))
(assert
 (>= y 0.0))
(assert
 (>= w 0.0))
(assert
 (let ((?x95 (- (- (* 3.0 z) y) w)))
 (>= ?x95 0.0)))
(assert
 (let ((?x82 (* 2.0 w)))
 (let ((?x26 (+ (+ (- x) (* 2.0 y)) ?x82)))
 (>= ?x26 0.0))))
(assert
 (let ((?x28 (* 3.0 x)))
 (let ((?x56 (- ?x28 z)))
 (let ((?x49 (- ?x56 w)))
 (>= ?x49 0.0)))))
(assert
 (let ((?x28 (* 3.0 x)))
 (let ((?x56 (- ?x28 z)))
 (let ((?x48 (- ?x56 y)))
 (>= ?x48 0.0)))))
(assert
 (= (* x (- (- (* 3.0 z) y) w)) 0.0))
(assert
 (= (* z (+ (+ (- x) (* 2.0 y)) (* 2.0 w))) 0.0))
(assert
 (= (* y (- (- (* 3.0 x) z) w)) 0.0))
(assert
 (= (* w (- (- (* 3.0 x) z) y)) 0.0))
(check-sat)
