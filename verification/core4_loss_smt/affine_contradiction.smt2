; benchmark generated from python API
(set-info :status unknown)
(declare-fun u () Real)
(declare-fun v () Real)
(declare-fun C () Real)
(declare-fun K () Real)
(assert
 (> u 0.0))
(assert
 (> v u))
(assert
 (< C 0.0))
(assert
 (let ((?x23 (+ C (* K u))))
 (> ?x23 0.0)))
(assert
 (<= (+ C (* K v)) 0.0))
(check-sat)
