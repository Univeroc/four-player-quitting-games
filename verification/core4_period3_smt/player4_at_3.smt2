; benchmark generated from python API
(set-info :status unknown)
(declare-fun x () Real)
(declare-fun y () Real)
(declare-fun r () Real)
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
 (let ((?x21 (- 1.0 x)))
 (let ((?x28 (* 2.0 ?x21)))
 (let ((?x169 (* ?x28 r)))
 (>= ?x169 ?x55)))))))
(assert
 (let ((?x57 (* x y)))
 (let ((?x45 (* 3.0 x)))
 (let ((?x55 (- 2.0 ?x45)))
 (let ((?x58 (+ ?x55 ?x57)))
 (let ((?x21 (- 1.0 x)))
 (let ((?x28 (* 2.0 ?x21)))
 (let ((?x169 (* ?x28 r)))
 (<= ?x169 ?x58)))))))))
(assert
 (> r 0.0))
(assert
 (let ((?x12 (- 1.0 y)))
 (< r ?x12)))
(assert
 (let ((?x12 (- 1.0 y)))
 (let ((?x47 (* ?x12 (+ 1.0 (* 3.0 x)))))
 (> ?x47 1.0))))
(assert
 (let ((?x12 (- 1.0 y)))
 (let ((?x73 (* 18.0 r)))
 (> ?x73 ?x12))))
(assert
 (let ((?x12 (- 1.0 y)))
 (let ((?x73 (* 18.0 r)))
 (let ((?x259 (- ?x73 ?x12)))
 (let ((?x331 (* ?x259 ?x12)))
 (let ((?x44 (+ ?x12 (* (- 3.0 (* 2.0 y)) x))))
 (let ((?x131 (+ (* (* (* 68.0 r) x) ?x12) (* (* ?x259 (- 1.0 x)) r))))
 (<= ?x131 (* ?x44 ?x331)))))))))
(assert
 (let ((?x12 (- 1.0 y)))
 (let ((?x73 (* 18.0 r)))
 (let ((?x259 (- ?x73 ?x12)))
 (let ((?x331 (* ?x259 ?x12)))
 (let ((?x260 (* (- 4.0 (+ 1.0 (* 3.0 y))) r)))
 (let ((?x131 (+ (* (* (* 68.0 r) x) ?x12) (* (* ?x259 (- 1.0 x)) r))))
 (let ((?x341 (* 3.0 y)))
 (let ((?x166 (+ 1.0 ?x341)))
 (let ((?x311 (* 4.0 r)))
 (let ((?x312 (- ?x311 ?x166)))
 (<= (* ?x312 ?x131) (* ?x260 ?x331)))))))))))))
(assert
 (let ((?x260 (* (- 4.0 (+ 1.0 (* 3.0 y))) r)))
(let ((?x12 (- 1.0 y)))
(let ((?x47 (* ?x12 (+ 1.0 (* 3.0 x)))))
(let ((?x341 (* 3.0 y)))
(let ((?x166 (+ 1.0 ?x341)))
(let ((?x311 (* 4.0 r)))
(let ((?x312 (- ?x311 ?x166)))
(<= (* ?x312 ?x47) ?x260)))))))))
(check-sat)
