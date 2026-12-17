; benchmark generated from python API
(set-info :status unknown)
(declare-fun p () Real)
(declare-fun eta () Real)
(declare-fun span () Real)
(assert
 (>= p 0.0))
(assert
 (<= p 1.0))
(assert
 (> eta 0.0))
(assert
 (>= span eta))
(assert
 (<= (* (* 4.0 span) (- 1.0 p)) eta))
(assert
 (< (* 2.0 (- eta (* (* 2.0 span) (- 1.0 p)))) eta))
(check-sat)
